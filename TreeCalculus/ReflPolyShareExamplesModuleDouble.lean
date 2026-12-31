/-
# The fixed exponential separation inside the final tier/group checker

The singleton group compiles to exactly the same literal fixed program as
the separately checked early example. Thus its ordinary exponential lower
bound and linear memo bound concern an accepted program of the final
language too; no ideal source cost is transferred into the result.

**`rps14ModuleDouble_checked`** proves final-language acceptance, and
**`rps14ModuleDouble_code`** identifies its literal compiled tree with the
fixed doubling program. **`rps14ModuleDouble_separation`** gives memo charge
at most 534+1076*j and ordinary charge at least 2^j, together with the
j-new-node graph and the expanded-size equation.

Not proved here. The ordinary lower bound counts actual EvalDisp dispatches;
the memo upper bound counts EvalMS applications. Neither result prices
hashing, equality, code generation, allocation or expanded output
serialization. This fixed unary family does not establish a normal-DAG-size
bound or a multiple-normal-coordinate recursion theorem.
-/
import TreeCalculus.ReflPolyShareExamplesDisp
import TreeCalculus.ReflPolyShareExamplesGroups

namespace TreeCalculus
namespace Tree

def rps14ModuleDoubleDef : rps14GroupDef :=
  ⟨.safe,.fork (.recur false 0 .safe) (.recur false 0 .safe),
    .fork (.recur false 0 .safe) (.recur true 0 .safe)⟩

def rps14ModuleDouble : rps14Module := .group .empty [rps14ModuleDoubleDef]

theorem rps14ModuleDouble_checked : rps14ModuleCheck rps14ModuleDouble=true := rfl

theorem rps14ModuleDouble_code : rps14ModuleCompile rps14ModuleDouble 0=rps14Compile rps14Double := rfl

/-- Independent final-language equations yield the same doubled result. -/
theorem rps14ModuleDouble_value (j : Nat) (s : Tree) :
    ((rps14ModuleValues rps14ModuleDouble (num j) s)[0]?.getD .leaf)=rps14Doubled s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Tree.fork ((rps14ModuleValues rps14ModuleDouble (num j) s)[0]?.getD .leaf)
      ((rps14ModuleValues rps14ModuleDouble (num j) s)[0]?.getD .leaf)=
      Tree.fork (rps14Doubled s j) (rps14Doubled s j)
    rw [ih]

/-- The final accepted-language fixed-program separation is nonvacuous for
every unary input and every external safe root and correct initial table. -/
theorem rps14ModuleDouble_separation (j : Nat) (s : Tree) {M : Memo} (hM : MemoOK M) :
    rps14ModuleCheck rps14ModuleDouble=true ∧
    (∃ k M', EvalMS .app M (rps14ModuleCompile rps14ModuleDouble 0) (.fork (num j) s)
      (rps14Doubled s j) k M' ∧ k ≤ 534+1076*j) ∧
    (∃ k, EvalDisp (rps14ModuleCompile rps14ModuleDouble 0) (.fork (num j) s)
      (rps14Doubled s j) k ∧ 2^j ≤ k) ∧
    rps14GraphOK (rps14DoubleGraph j) ∧ rps14GraphNodes (rps14DoubleGraph j)=j ∧
    rps14GraphValue s (rps14DoubleGraph j) j=rps14Doubled s j ∧
    (rps14Doubled s j).size+1=2^j*(s.size+1) := by
  obtain ⟨_,hrest⟩ := rps14Fixed_separation j s hM
  exact ⟨rps14ModuleDouble_checked,by simpa only [rps14ModuleDouble_code] using hrest⟩

end Tree
end TreeCalculus

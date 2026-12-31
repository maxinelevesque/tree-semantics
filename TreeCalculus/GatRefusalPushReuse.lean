import TreeCalculus.GatRefusalPushBasic

namespace TreeCalculus
namespace Gat

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 850000

theorem grpReuse_cost (kN p x y : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork kN (.fork p (.fork x y))]
      r15RefRecReuseF (r15RefRecReuse kN p x y) (grpReuseWork kN p x y) := by
  cases x with
  | stem s =>
    cases y with
    | stem impl =>
      cases impl with
      | fork tag rhs =>
        cases tag with
        | leaf =>
          cases rhs with
          | fork lam inner =>
            cases inner with
            | fork tag2 rhs2 =>
              cases tag2 with
              | leaf =>
                cases rhs2 with
                | fork box psi =>
                  have i1 := r15RefRecursiveOld_cost (gsuEq_cost s lam)
                  have i2 := r15RefRecursiveOld_cost (gsuEq_cost box (gpwQ kN lam))
                  have iz := r15RefRecursiveOld_cost (gsuSizeB_cost p)
                  have il := r15RefRecursiveOld_cost (gsuLL_cost (gpwSizeB p) kN).1
                  by_cases h1 : s = lam <;> by_cases h2 : box = gpwQ kN lam <;>
                    cases hb : (gpwLL (gpwSizeB p) kN).1 <;>
                    rw [hb] at il <;>
                    simp only [h1, h2, decide_true, decide_false] at i1 i2 <;>
                    simp [grpReuseWork, r15RefRecReuse, h1, h2, hb] <;>
                    unfold r15RefRecReuseF r15RefReuseWork r15RefNecWork gpwQ gpwBox at * <;>
                    r15Ref_run
                | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run
              | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run
            | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run
          | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run
        | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run
      | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run
    | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run
  | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecReuseF; r15Ref_run

end Gat
end TreeCalculus

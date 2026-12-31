import TreeCalculus.GatRefusalPushReuse

namespace TreeCalculus
namespace Gat

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 850000

theorem grpSeal_cost (kN q x : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork kN (.fork q x)] r15RefRecSealF
      (r15RefRecSeal kN q x) (grpSealWork kN q x) := by
  cases x with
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
                have ie := r15RefRecursiveOld_cost (gsuEq_cost box (gpwQ kN lam))
                have izq := r15RefRecursiveOld_cost (gsuSizeB_cost q)
                have izk := r15RefRecursiveOld_cost (gsuSizeB_cost kN)
                have ia := r15RefRecursiveOld_cost (gsuAdd_cost (gpwSizeB q) (gpwSizeB kN))
                have ib := r15RefRecursiveOld_cost
                  (gsuAdd_cost (gpwAdd (gpwSizeB q) (gpwSizeB kN)) gpwSeven)
                have ic := r15RefRecursiveOld_cost (gsuAdd_cost kN (r15RefRecDelta kN q))
                have ine := r15RefCanon_cost (gpwAdd kN (r15RefRecDelta kN q))
                by_cases he : box = gpwQ kN lam <;>
                  simp only [he, decide_true, decide_false] at ie <;>
                  simp only [grpSealWork, r15RefRecSeal, he, ite_true, ite_false] <;>
                  unfold r15RefRecSealF r15RefSealWork r15RefRecDelta gpwQ gpwBox gpwSeven at * <;>
                  r15Ref_run
              | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecSealF; r15Ref_run
            | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecSealF; r15Ref_run
          | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecSealF; r15Ref_run
        | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecSealF; r15Ref_run
      | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecSealF; r15Ref_run
    | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecSealF; r15Ref_run
  | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecSealF; r15Ref_run

end Gat
end TreeCalculus

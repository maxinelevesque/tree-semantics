import TreeCalculus.GatRefusalPushSeal

namespace TreeCalculus
namespace Gat

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000

theorem grpTail_cost (kN p q x y : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork kN (.fork p (.fork q (.fork x y)))]
      r15RefRecTailF (r15RefRecTail kN p q x y) (grpTailWork kN p q x y) := by
  cases x with
  | stem impl =>
    cases impl with
    | fork tag rhs =>
      cases tag with
      | leaf =>
        cases rhs with
        | fork box psi =>
          cases y with
          | stem impl2 =>
            cases impl2 with
            | fork tag2 rhs2 =>
              cases tag2 with
              | leaf =>
                cases rhs2 with
                | fork ante lam =>
                  -- Stop at the first failed guard, just as the helper does.
                  simp only [grpTailWork, r15RefRecTail]
                  by_cases hbox : box = gpwQ kN lam
                  · subst box
                    by_cases hante : ante = gpwImp (gpwQ kN lam) psi
                    · subst ante
                      by_cases hk : p.size + q.size + 5 ≤ gpwVal kN
                      · have hb : (gpwLL (r15RefRecTailGrade p q) kN).1 = true := by
                          simp [gpwLL_eq, r15RefRecTailGrade_val, hk]
                        rw [ite_eq_left ⟨rfl, rfl, hb⟩]
                        exact r15RefTail_cost kN p q lam psi hk
                      · have hb : (gpwLL (r15RefRecTailGrade p q) kN).1 = false := by
                          simp [gpwLL_eq, r15RefRecTailGrade_val, hk]
                        rw [ite_eq_right (fun h => Bool.noConfusion (hb.symm.trans h.2.2))]
                        have ie := r15RefRecursiveOld_cost (gsuEq_cost (gpwQ kN lam) (gpwQ kN lam))
                        have ie2 := r15RefRecursiveOld_cost
                          (gsuEq_cost (gpwImp (gpwQ kN lam) psi) (gpwImp (gpwQ kN lam) psi))
                        have izp := r15RefRecursiveOld_cost (gsuSizeB_cost p)
                        have izq := r15RefRecursiveOld_cost (gsuSizeB_cost q)
                        have ia := r15RefRecursiveOld_cost (gsuAdd_cost (gpwSizeB p) (gpwSizeB q))
                        have ib := r15RefRecursiveOld_cost
                          (gsuAdd_cost (gpwAdd (gpwSizeB p) (gpwSizeB q)) gpwFive)
                        have il := r15RefRecursiveOld_cost (gsuLL_cost (r15RefRecTailGrade p q) kN).1
                        rw [hb] at il
                        simp only [] at ie ie2
                        unfold r15RefRecTailF r15RefTailWork r15RefRecTailGrade gpwImp gpwQ gpwBox gpwFive at *
                        r15Ref_run
                    · rw [ite_eq_right (fun h => hante h.2.1)]
                      have ie := r15RefRecursiveOld_cost (gsuEq_cost (gpwQ kN lam) (gpwQ kN lam))
                      have ie2 := r15RefRecursiveOld_cost (gsuEq_cost ante (gpwImp (gpwQ kN lam) psi))
                      simp only [] at ie
                      simp only [hante, decide_false] at ie2
                      unfold r15RefRecTailF r15RefTailWork gpwImp gpwQ gpwBox at *
                      r15Ref_run
                  · rw [ite_eq_right (fun h => hbox h.1)]
                    have ie := r15RefRecursiveOld_cost (gsuEq_cost box (gpwQ kN lam))
                    simp only [hbox, decide_false] at ie
                    unfold r15RefRecTailF r15RefTailWork gpwImp gpwQ gpwBox at *
                    r15Ref_run
                | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run
              | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run
            | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run
          | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run
        | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run
      | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run
    | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run
  | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecTailF; r15Ref_run

end Gat
end TreeCalculus

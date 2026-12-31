/-
# One literal U_1 running two genuinely copying source programs

**`rpu14U_copy`** returns the duplicated normal input and **`rpu14U_fold`**
returns its unary structural size, for arbitrary normal inputs through the
same actual U_1 tree. Their source-only certificates and full unary padding
are checked at run time. **`rpu14U_leaf_default`** proves an invalid-root
default in that same tree. **`rpu14U_examples_cost`** charges its actual
compiled execution by the assembled checked program's polynomial.

Not proved here. The concrete admission grammar contains two tables; full
all-source canonical admission and the fresh padded-code hierarchy remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertUExec

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14U_certificate_accept {rules : List Rpu14Schema} {d : Nat}
    {source entry allowance compiled : Tree}
    (p : Rpu14CertProof rules (rpu14Claim 35 [source,entry,num d,allowance,compiled] (stem leaf)))
    (x : Tree) : rpu14UAccept rules d
      (rpu14VerticalInput p.code source entry allowance compiled x)=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨p.good p.code,?_⟩
  apply (rpu14URoot_binding d _).mpr
  exact ⟨rfl,p.node,p.label⟩

def rpu14UOne : Tree := rpu14UTree rpu14VerticalRules 1

theorem rpu14U_copy (x s : Tree) :
    Eval rpu14UOne (fork (rpu14VerticalCopyInput x) s) (fork x x) := by
  have ha := rpu14U_certificate_accept rpu14VerticalCopyCertificate x
  apply (rpu14U_valid_iff ha s (fork x x)).mpr
  change Eval (fxEntry (rptProg rpu14VerticalCopyDefs) 0) (fork x leaf) (fork x x)
  exact (rpt_eval_iff rpu14Vertical_resources.1
    (show rpu14VerticalCopyDefs[0]?=some (.plain (.fork (.var 1) (.var 1))) from rfl) _ _).1
    (rpu14VerticalCopy_run x leaf)

theorem rpu14U_fold (x s : Tree) :
    Eval rpu14UOne (fork (rpu14VerticalFoldInput x) s) (num x.size) := by
  have ha := rpu14U_certificate_accept rpu14VerticalFoldCertificate x
  apply (rpu14U_valid_iff ha s (num x.size)).mpr
  change Eval (fxEntry (rptProg rpu14VerticalFoldDefs) 2) (fork x leaf) (num x.size)
  exact (rpt_eval_iff rpu14Vertical_resources.2.1
    (show rpu14VerticalFoldDefs[2]?=some (.plain rpu14VerticalFoldOut) from rfl) _ _).1
    (rpu14VerticalFold_run x leaf)

theorem rpu14U_leaf_rejected (d : Nat) : rpu14UAccept rpu14VerticalRules d leaf=false := by
  have hn : ¬(∃ payload, rpu14FrameAt 0 leaf=fork rpu14ProofMarker payload) := by
    rintro ⟨payload,h⟩
    cases h
  have hr : (rpu14URootPred d).value leaf=false := by
    cases he : (rpu14URootPred d).value leaf with
    | false => rfl
    | true => exact False.elim (hn ((rpu14URoot_binding d leaf).mp he).2.1)
  simp only [rpu14UAccept,hr,Bool.and_false]

theorem rpu14U_leaf_default (s : Tree) : Eval rpu14UOne (fork leaf s) leaf :=
  rpu14U_invalid_eval rpu14VerticalRules 1 (rpu14U_leaf_rejected 1) s

theorem rpu14U_examples_cost (x s : Tree) :
    (∃ m, EvalC rpu14UOne (fork (rpu14VerticalCopyInput x) s) (fork x x) m ∧
      m≤rpu14UC rpu14VerticalRules 1*((rpu14VerticalCopyInput x).size+1)^(rpu14Uq rpu14VerticalRules 1)+18) ∧
    (∃ m, EvalC rpu14UOne (fork (rpu14VerticalFoldInput x) s) (num x.size) m ∧
      m≤rpu14UC rpu14VerticalRules 1*((rpu14VerticalFoldInput x).size+1)^(rpu14Uq rpu14VerticalRules 1)+18) := by
  constructor
  · obtain ⟨r,m,he,hm⟩ := rpu14U_runtime rpu14VerticalRules 1 (rpu14VerticalCopyInput x) s
    have hr := he.eval.det (rpu14U_copy x s)
    exact ⟨m,hr ▸ he,hm⟩
  · obtain ⟨r,m,he,hm⟩ := rpu14U_runtime rpu14VerticalRules 1 (rpu14VerticalFoldInput x) s
    have hr := he.eval.det (rpu14U_fold x s)
    exact ⟨m,hr ▸ he,hm⟩

end Tree
end TreeCalculus

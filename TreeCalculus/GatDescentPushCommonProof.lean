import TreeCalculus.GatDescentPushMatchedTask

namespace TreeCalculus.Gat
set_option maxRecDepth 30000

/-- The common target has one sort, one operation and four laws.
Symmetry of its last law proves the query independently of migration. -/
theorem n3pCommon_proof :
    check n3pBothQ n3pSwapTask (.symm (n3pMVAxD 5 2)) = true := by
  decide +kernel

/-- Same target, same query, same initial state. A negative answer rejects
the carried evidence even though the displayed alternative proof checks. -/
theorem n3pMatched_evidence :
    check n3pBothQ n3pSwapTask (.symm (n3pMVAxD 5 2)) = true ∧
    n3pBothArm n3pSCF2 false ∧ n3pBothArm n3pSwapF true :=
  ⟨n3pCommon_proof, n3pMatched_task.2⟩

end TreeCalculus.Gat

/-
# Controller2 admission and chain cost

The old layout tests the outer constructor of the allowance. Admission
does not validate the tail. Preserve this behavior as a control rather
than relying on an implicit assumption that every input encodes a Nat.
-/
import TreeCalculus.GatDescentPushController2
import TreeCalculus.GatDescentPushInstall

set_option autoImplicit false
namespace TreeCalculus.Gat

theorem n3pC2_stem (pres c p u r : Tree) {k : Nat} (h : Tree.EvalC c p r k) :
    Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork (.stem u) c)) p)
      (.fork (.fork pres (.fork u c)) r) (k + 120) := by
  have hs : Tree.EvalC (gfbComp n3pC2Sel n3pC2Pos)
      (.fork (.fork pres (.fork (.stem u) c)) p) n3pC2Build 24 :=
    r15NetCompose_cost (n3pC2Pos_stem pres c p u)
      (Tree.EvalC.tstem (n3pC2K_exec n3pC2Build .leaf))
  exact (Tree.EvalC.s hs (gtiI_run _) (n3pC2Build_exec pres c p u r h)).cast (by omega)

/-- The first call executes the identity even on a non-numeral. The next
call on its exact returned state refuses without a premise about the payload. -/
theorem n3pC2_bad_tail (pres p q u v : Tree) :
    let a := Tree.stem (.fork u v)
    let s := Tree.fork pres (.fork (.fork u v) Tree.idT)
    (∀ n, a ≠ Tree.num n) ∧
    Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork a Tree.idT)) p) (.fork s p) 124 ∧
    Tree.EvalC n3pC2Ctl (.fork s q) (.fork s .leaf) 38 := by
  intro a s
  refine ⟨?_, n3pC2_stem pres _ p _ _ (gtiI_run p), n3pC2_refuse_malformed pres _ q u v⟩
  intro n he
  change Tree.stem (.fork u v) = Tree.num n at he
  cases n with
  | zero => simp [Tree.num] at he
  | succ n =>
    cases n <;> simp [Tree.num] at he

/-- A bound on the additional use of the receiver in this specific chain.
The previously compiled installation still contributes its full cost. -/
theorem n3pC2Chain_count {out : Tree} {k : Nat}
    (h : Tree.EvalC n3pC2Chain (.fork n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0)) out k) :
    out = .fork (n3pCtlState n3pKP1 0 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)) Tree.tt ∧
    k = n3pK1Cost + 5 + 2 + (n3pKRcW1 + 18 + 120) + 2 ∧
    k < n3pK1Cost + (10 ^ 9 + 129) := by
  obtain ⟨hr, hk⟩ := h.det n3pC2Chain_exec
  have hb := n3pKRc1_ceiling
  exact ⟨hr, hk, by omega⟩

end TreeCalculus.Gat

/-
Non-root co-import regression for N3 Controller2 review finding C2-1
(`N3-CONTROLLER2-REVIEW-R2.md` §4).

Imports `GatDescentPushInstall` and `GatDescentPushController2` into one
environment. Before the C2-1 rename both declared `TreeCalculus.Gat.n3pC2`
(a `Deriv` in Install, a `Tree` in Controller2), so any such import failed.
This file declares no constants: it uses only `#check` and anonymous
`example`s, as validation commands. It pins that both names elaborate with
their own types, that the bare name `n3pC2` resolves to Install's `Deriv`,
that the three definitions keep their bodies (`rfl`), and that representative
statements from both files are usable verbatim in the shared environment.

Not for root, the Audit or `index/`. It adds no mathematics and no axiom
statement. A source-level duplicate-name scan is not compiler evidence; only
an actual elaboration of this file is.

Run this diagnostic separately from the library.
-/
import TreeCalculus.GatDescentPushInstall
import TreeCalculus.GatDescentPushController2

set_option autoImplicit false

namespace TreeCalculus.Gat

-- 1. Fully qualified names and their types.
#check (TreeCalculus.Gat.n3pC2 : TreeCalculus.Gat.Deriv)
#check (TreeCalculus.Gat.n3pC2Ctl : TreeCalculus.Tree)
#check (TreeCalculus.Gat.n3pC2Chain : TreeCalculus.Tree)

-- 2. Bare-name resolution in the shared namespace.
example : Deriv := n3pC2
example : Tree := n3pC2Ctl

-- 3. Bodies pinned definitionally.
example : TreeCalculus.Gat.n3pC2 = gmD n3pP1 n3pP2 n3pF2 n3pD2 n3pJ1 n3pC1 := rfl
example : TreeCalculus.Gat.n3pC2Ctl =
    .fork (.stem (gfbComp n3pC2Sel n3pC2Pos)) Tree.idT := rfl
example : n3pC2Chain = gfbComp n3pC2Ctl (gfbComp gnpRouteUnwrap n3pK1) := rfl

-- 4. Statements from both files, used verbatim in the shared environment.
example : n3pTranslate n3pP1 n3pP2 n3pF2 n3pD2 n3pJ1 n3pC1 = some n3pC2 :=
  n3pStep2_translate

example (pres c p r : Tree) (t : Nat) {k : Nat} (h : Tree.EvalC c p r k) :
    Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork (Tree.num (t + 1)) c)) p)
      (.fork (.fork pres (.fork (Tree.num t) c)) r) (k + 120) :=
  n3pC2_admit pres c p r t h

example :
    Tree.EvalC n3pC2Chain (.fork n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0))
      (.fork (n3pCtlState n3pKP1 0 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)) Tree.tt)
      (n3pK1Cost + 5 + 2 + (n3pKRcW1 + 18 + 120) + 2) :=
  n3pC2Chain_exec

#check @TreeCalculus.Gat.n3pC2_unique
#check @TreeCalculus.Gat.n3pC2Chain_next_refused

end TreeCalculus.Gat

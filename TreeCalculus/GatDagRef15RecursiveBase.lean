/-
UNCOMPILED continuation: executable mirrors for all six reviewed DAG opcodes.
Recursive results carry the inferred formula; physical grades are recomputed
from the actual stored child trees, and paid in the runtime recurrence.
No external communication or concurrent arbitrary-DAG lane is imported.
-/
import TreeCalculus.GatRefusalCheapDagLob
import TreeCalculus.GatSearchClosedArith

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem r15RefBinary_pos {t : Tree} (h : gsc14Binary t) (hne : t ≠ .leaf) :
    0 < gpwVal t := by
  cases h with
  | zero => exact False.elim (hne rfl)
  | odd h => simp only [gpwVal]; omega
  | even h hp => simp only [gpwVal]; omega

theorem r15RefBinary_inj {x y : Tree} (hx : gsc14Binary x) (hy : gsc14Binary y)
    (hv : gpwVal x = gpwVal y) : x = y := by
  induction hx generalizing y with
  | zero => cases hy <;> simp only [gpwVal] at hv <;> first | rfl | omega
  | odd hx ih =>
    cases hy with
    | zero => simp only [gpwVal] at hv; omega
    | odd hy => congr 1; exact ih hy (by simp only [gpwVal] at hv; omega)
    | even hy hp => simp only [gpwVal] at hv; omega
  | even hx hp ih =>
    cases hy with
    | zero => simp only [gpwVal] at hv; omega
    | odd hy => simp only [gpwVal] at hv; omega
    | even hy hq => congr 1; exact ih hy (by simp only [gpwVal] at hv; omega)

theorem r15RefN_binary (n : Nat) : gsc14Binary (gpwN n) := by
  suffices ∀ f n, n ≤ f → gsc14Binary (gpwNf f n) from this n n (Nat.le_refl _)
  intro f
  induction f with
  | zero =>
    intro n hn
    exact .zero
  | succ f ih =>
    intro n hn
    by_cases hz : n = 0
    · subst n; simp only [gpwNf, ite_true]; exact .zero
    · have hhalf : n/2 ≤ f := by omega
      have hh := ih (n/2) hhalf
      by_cases ho : n%2 = 1
      · simpa only [gpwNf, gpwIfF hz, gpwIfT ho] using gsc14Binary.odd hh
      · have hv := gpwVal_Nf f (n/2) hhalf
        have hmod := Nat.mod_lt n (by omega : 0 < 2)
        have hp : 0 < gpwVal (gpwNf f (n/2)) := by omega
        simpa only [gpwNf, gpwIfF hz, gpwIfF ho] using gsc14Binary.even hh hp

/-- Normalize any numeral tree, including discarded fork-left payloads. -/
def r15RefCanon : Tree → Tree
  | .leaf => .leaf
  | .stem t => .stem (r15RefCanon t)
  | .fork _ t => match r15RefCanon t with
    | .leaf => .leaf
    | u => .fork .leaf u

theorem r15RefCanon_binary (t : Tree) : gsc14Binary (r15RefCanon t) := by
  induction t with
  | leaf => exact .zero
  | stem t ih => exact .odd ih
  | fork a t ia ih =>
    cases he : r15RefCanon t with
    | leaf => simp only [r15RefCanon, he]; exact .zero
    | stem u =>
      simp only [r15RefCanon, he]
      exact .even (by rw [← he]; exact ih) (by simp only [gpwVal]; omega)
    | fork u v =>
      simp only [r15RefCanon, he]
      exact .even (by rw [← he]; exact ih)
        (r15RefBinary_pos (by rw [← he]; exact ih) (by intro h; cases h))

theorem r15RefCanon_val (t : Tree) : gpwVal (r15RefCanon t) = gpwVal t := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [r15RefCanon, gpwVal, ih]
  | fork a t ia ih =>
    cases he : r15RefCanon t <;> simp only [r15RefCanon, he, gpwVal] at * <;> omega

theorem r15RefCanon_eq (t : Tree) : r15RefCanon t = gpwN (gpwVal t) :=
  r15RefBinary_inj (r15RefCanon_binary t) (r15RefN_binary _) (by rw [r15RefCanon_val, gpwVal_N])

def r15RefUnwrap : Tree → Tree
  | .stem (.fork s _) => .stem s
  | _ => .leaf

def r15RefRecMP : Tree → Tree → Tree
  | .stem (.fork .leaf (.fork A B)), .stem A' => if A = A' then .stem B else .leaf
  | _, _ => .leaf

def r15RefRecNec (kN p : Tree) : Tree → Tree
  | .stem s => if (gpwLL (gpwSizeB p) kN).1 then .stem (gpwQ kN s) else .leaf
  | _ => .leaf

def r15RefRecReuse (kN p : Tree) : Tree → Tree → Tree
  | .stem s, .stem (.fork .leaf (.fork lam (.fork .leaf (.fork box psi)))) =>
      if s = lam ∧ box = gpwQ kN lam ∧ (gpwLL (gpwSizeB p) kN).1 = true
      then .stem psi else .leaf
  | _, _ => .leaf

def r15RefRecDelta (kN q : Tree) : Tree :=
  gpwAdd (gpwAdd (gpwSizeB q) (gpwSizeB kN)) gpwSeven

def r15RefRecSeal (kN q : Tree) : Tree → Tree
  | .stem (.fork .leaf (.fork lam (.fork .leaf (.fork box psi)))) =>
      if box = gpwQ kN lam then
        .stem (gpwImp (gpwQ kN lam)
          (gpwQ (r15RefCanon (gpwAdd kN (r15RefRecDelta kN q))) psi))
      else .leaf
  | _ => .leaf

def r15RefRecTailGrade (p q : Tree) : Tree :=
  gpwAdd (gpwAdd (gpwSizeB p) (gpwSizeB q)) gpwFive

def r15RefRecTail (kN p q : Tree) : Tree → Tree → Tree
  | .stem s@(.fork .leaf (.fork box psi)), .stem (.fork .leaf (.fork ante lam)) =>
      if box = gpwQ kN lam ∧ ante = s ∧ (gpwLL (r15RefRecTailGrade p q) kN).1 = true
      then .stem psi else .leaf
  | _, _ => .leaf

/-- Structural recursion on the actual serialized certificate, not on proofs. -/
def r15RefRecursive (Ax : Tree) : Tree → Tree
  | .fork a b => r15RefUnwrap (gpwChkT Ax .leaf (.fork a b))
  | .stem (.fork (.stem .leaf) (.fork p q)) =>
      r15RefRecMP (r15RefRecursive Ax p) (r15RefRecursive Ax q)
  | .stem (.fork (.stem (.stem (.stem .leaf))) (.fork kN p)) =>
      r15RefRecNec kN p (r15RefRecursive Ax p)
  | .stem (.fork (.stem (.stem .leaf)) (.fork kN (.fork p q))) =>
      r15RefRecReuse kN p (r15RefRecursive Ax p) (r15RefRecursive Ax q)
  | .stem (.fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN q)) =>
      r15RefRecSeal kN q (r15RefRecursive Ax q)
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem .leaf))))) (.fork kN (.fork p q))) =>
      r15RefRecTail kN p q (r15RefRecursive Ax p) (r15RefRecursive Ax q)
  | _ => .leaf

theorem r15RefOld_unwrap {Ax p s : Tree} {c : Nat} (hp : GpwChkR Ax .leaf p s c) :
    r15RefUnwrap (gpwChkT Ax .leaf p) = .stem s := by
  have hr := gpwChkT_rel Ax .leaf p
  rw [gpwChk_of_R hp] at hr
  obtain ⟨cT, he, hv⟩ := hr
  simp only [r15RefUnwrap, he]

theorem r15RefRecDelta_val (kN q : Tree) :
    gpwVal (r15RefRecDelta kN q) = q.size + kN.size + 7 := by
  simp only [r15RefRecDelta, gpwAdd_val, gpwSizeB_val, gpwSeven, gpwVal]

theorem r15RefRecTailGrade_val (p q : Tree) :
    gpwVal (r15RefRecTailGrade p q) = p.size + q.size + 5 := by
  simp only [r15RefRecTailGrade, gpwAdd_val, gpwSizeB_val, gpwFive, gpwVal]

/-- Every accepted baseline certificate, including all recursive Lob nodes,
is computed to exactly the SAME formula by this raw executable checker. -/
theorem r15RefRecursive_complete {Ax s : Tree} {p : grc14Dag}
    (h : grc14DagR Ax p s) : r15RefRecursive Ax (grc14DagCode p) = .stem s := by
  induction h with
  | @old t s c hp =>
    have hc := gpwChk_of_R hp
    cases t with
    | leaf => simp [gpwChk] at hc
    | stem t => simp [gpwChk] at hc
    | fork a b => exact r15RefOld_unwrap hp
  | mp hp hq ip iq => simp [grc14DagCode, Tree.num, r15RefRecursive, ip, iq, r15RefRecMP, gpwImp]
  | nec hp hk ip =>
    simp only [grc14DagSize] at hk
    simp [grc14DagCode, Tree.num, r15RefRecursive, ip, r15RefRecNec,
      gpwLL_eq, gpwSizeB_val, hk]
  | reuse hp hq hk ip iq =>
    simp only [grc14DagCode, Tree.num, r15RefRecursive, ip, iq, r15RefRecReuse, gpwImp,
      gpwLL_eq, gpwSizeB_val]
    simp only [grc14DagSize] at hk
    simp [hk]
  | @«seal» q kN lam psi hq iq =>
    simp only [grc14DagCode, Tree.num, r15RefRecursive, iq, r15RefRecSeal, gpwImp]
    rw [r15RefCanon_eq, gpwAdd_val, r15RefRecDelta_val]
    rfl
  | tail hp hq hk ip iq =>
    simp only [grc14DagCode, Tree.num, r15RefRecursive, ip, iq, r15RefRecTail, gpwImp,
      gpwLL_eq, r15RefRecTailGrade_val]
    simp only [grc14DagSize] at hk
    simp [hk]

end Gat
end TreeCalculus

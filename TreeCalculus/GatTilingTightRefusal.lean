/-
# Certificates for budget refusals of true, good proposals

A proposal can be good and still have no proof within the agent's budget.
**`gtoGoodNoBox`** gives an object-system proof of that bounded
unprovability for a concrete family: a budget-`k` clone refuses a bad
successor and returns the safe default, so the clone itself is a good
proposal; a parent budget `j` in `gtiObst`'s window cannot prove its safety.
The premises are runs, true level hypotheses and the explicit arithmetic
window, with no assumed unprovability or refusal certificate.

The metatheoretic obstacle supplies unprovability; completeness of finite
search supplies a failed run, and `gsuSearch_cost` prices its certificate
by a total computable expression. R1 and determinism turn that run into an
object-system no-box proof. R3 then gives the failed search inside the
system (**`gtoSearchRefusal`**), and the agent's code gives the certified
default answer (**`gtoGoodRefusal`**). **`gtoGoodRefusal_safe`** certifies
safety of the refusing parent. These hold over any sound `GtiSch`, and in
particular over the original `S₁`.

The generic conversion lemmas accept unprovability as input; the main good
proposal theorems discharge it with `gtiObst`. The run bound retains the
actual finite enumeration and can be prohibitively expensive. No search is
evaluated to construct these Lean proofs. The bounded obstacle follows the
Yudkowsky–Herreshoff setting [F §§2–4, round12-lit §T]; this finite-budget
certificate construction is not an assertion of their time-indexed tiling
or of model polymorphism (Fallenstein–Soares [F §§5–6]).

Not proved here. The later `GatRefusalCheap*` modules construct search-free
certificates for the empty-level original-S₁ instance in the frozen-box
extension, using a checked obstacle template and priced consistency. Their
serialized cost is linear in the explicit contradiction grade and data
sizes. Equal-budget obstacles remain open; the agents still search old S₁.
-/
import TreeCalculus.GatTilingTightObst
import TreeCalculus.GatSearchUpperBound

namespace TreeCalculus
namespace Gat

/-- Cost of an object-system no-box certificate, by the total failed-search bound. -/
def gtoNoBoxCost (P : GtiSch) (k : Nat) (φ : Tree) : Nat :=
  gsuSearchBound P.Ax (gpwN k) φ
    + 100 * (gpwSearchT.size + P.Ax.size + φ.size) + 100 * gpwB k + 100000

/-- A semantic bounded unprovability fact yields a priced object-system
certificate by finite search. The main theorems below derive its premise. -/
theorem gtoNoBox {P : GtiSch} {k : Nat} {φ : Tree} (hno : ¬ gpwPrv P.Ax k φ) :
    gpwPrv P.Ax (gtoNoBoxCost P k φ) (gpwImp (gpwBx k φ) .leaf) := by
  have hs : Tree.Eval gpwSearchT (.fork P.Ax (.fork (gpwN k) φ)) Tree.ff :=
    gpwSearchT_ff.2 (by rw [gpwVal_N]; exact hno)
  obtain ⟨n, hn⟩ := hs.cost
  have hb := gsuSearch_cost hn
  have r1 : gpwPrv P.Ax _ (gpwImp (gpwBx k φ)
      (gpwEv gpwSearchT (.fork P.Ax (.fork (gpwN k) φ)) Tree.tt)) :=
    P.r1 (gpwN k) φ
  have r4 := P.r4 gpwSearchT (.fork P.Ax (.fork (gpwN k) φ)) .leaf
  have hp := gpbPerm (gpbSyl r1 r4) (gpwPrv_run (Ax := P.Ax) hn)
  have hN := gpwN_size k
  refine gpwPrv_mono ?_ hp
  unfold gtoNoBoxCost
  simp only [gpwBx, gpwQ, gpwBox, gpwEv, gpwImp, Tree.size, Tree.tt, Tree.ff]
  omega

/-- Cost of applying converse search reflection R3 to the no-box certificate. -/
def gtoSearchRefusalCost (P : GtiSch) (k : Nat) (φ : Tree) : Nat :=
  gtoNoBoxCost P k φ + (gpwN k).size + φ.size + 20019

/-- **The system certifies its search's refusal, via an object no-box proof
and R3.** Soundness is not used as a surrogate for that object proof. -/
theorem gtoSearchRefusal {P : GtiSch} {k : Nat} {φ : Tree}
    (hno : ¬ gpwPrv P.Ax k φ) :
    gpwPrv P.Ax (gtoSearchRefusalCost P k φ)
      (gpwEv gpwSearchT (.fork P.Ax (.fork (gpwN k) φ)) Tree.ff) := by
  exact gpwPrv_mono (by unfold gtoSearchRefusalCost; omega)
    (gpwPrv_mp (P.r3 (gpwN k) φ) (gtoNoBox hno))

/-- Cost of certifying an agent's default answer, including its failed search. -/
def gtoRefusalCost (P : GtiSch) (G d : Tree) (Hs : List Tree) (k : Nat) (B x : Tree) : Nat :=
  gtoSearchRefusalCost P k (gtiWrap Hs (gtiSafe G B x))
    + 1000 * ((gtiAg P G d Hs k).size + (gtiQuery P G Hs k B x).size
      + B.size + x.size + d.size + gpwSearchT.size) + 300000

/-- The agent's closed refusal certificate follows from the priced R3 proof. -/
theorem gtoRefusal {P : GtiSch} {G d B x : Tree} {Hs : List Tree} {k : Nat}
    (hno : ¬ gtiPrv P Hs k (gtiSafe G B x)) :
    gpwPrv P.Ax (gtoRefusalCost P G d Hs k B x)
      (gpwEv (gtiAg P G d Hs k) (.fork B x) d) := by
  have hs : gpwPrv P.Ax _ (gpwEv gpwSearchT (gtiQuery P G Hs k B x) Tree.ff) :=
    gtoSearchRefusal hno
  have hr := gtiAgH_ff (d := d) (gpbW_prv gtiTop hs)
  have hp := gpwPrv_mp hr (gtiTop_prv (P := P))
  refine gpwPrv_mono ?_ hp
  unfold gtoRefusalCost
  simp only [gtiTop, gpwImp, gpwEv, Tree.size, Tree.ff]
  omega

/-- Cost of composing the certified default answer with the safe-default run. -/
def gtoRefusalSafeCost (P : GtiSch) (G d : Tree) (Hs : List Tree)
    (k : Nat) (B x : Tree) (nd : Nat) : Nat :=
  gtoRefusalCost P G d Hs k B x + nd
    + 100 * (G.size + (gtiAg P G d Hs k).size + B.size + x.size + d.size) + 50000

/-- The system certifies safety of the refusing agent. -/
theorem gtoRefusal_safe {P : GtiSch} {G d B x : Tree} {Hs : List Tree} {k nd : Nat}
    (hno : ¬ gtiPrv P Hs k (gtiSafe G B x)) (hd : Tree.EvalC G d Tree.tt nd) :
    gpwPrv P.Ax (gtoRefusalSafeCost P G d Hs k B x nd)
      (gtiSafe G (gtiAg P G d Hs k) (.fork B x)) := by
  have hc := gtoRefusal (d := d) hno
  have hp := gpwPrv_mp (gtiCompH (gpbW_prv gtiTop hc) hd) (gtiTop_prv (P := P))
  refine gpwPrv_mono ?_ hp
  unfold gtoRefusalSafeCost
  simp only [gtiTop, gpwImp, gpwEv, Tree.size, Tree.tt]
  omega

/-- **Bounded unprovability of a good proposal, as an object-system proof.**
The proposed clone is safe, but its safety has no proof in the parent's
budget. This premise is derived from runs and the bounded Löb window. -/
theorem gtoGoodNoBox {P : GtiSch} {G d C y a : Tree} {Hs : List Tree}
    {k j n1 n2 : Nat} (hHs : gtiAll P Hs)
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hd : Tree.Eval G d Tree.tt) (hw : gtoWindow P G d C y a Hs k j n1 n2) :
    gpwTrue P.Ax (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) ∧
      gpwPrv P.Ax (gtoNoBoxCost P j
        (gtiWrap Hs (gtiSafe G (gtiAg P G d Hs k) (.fork C y))))
        (gpwImp (gpwBx j (gtiWrap Hs
          (gtiSafe G (gtiAg P G d Hs k) (.fork C y)))) .leaf) :=
  ⟨gtiObst_true hHs hd hC.eval hG.eval, gtoNoBox (gtoWindow_obstacle hHs hC hG hw)⟩

/-- **A certified budget refusal of a true, good proposal.** The proposed
agent answers the safe default; the lower-budget parent refuses it because
its safety proof cannot fit, and the system proves the parent's answer. -/
theorem gtoGoodRefusal {P : GtiSch} {G d C y a : Tree} {Hs : List Tree}
    {k j n1 n2 : Nat} (hHs : gtiAll P Hs)
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hd : Tree.Eval G d Tree.tt) (hw : gtoWindow P G d C y a Hs k j n1 n2) :
    gpwTrue P.Ax (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) ∧
      gpwPrv P.Ax (gtoRefusalCost P G d Hs j (gtiAg P G d Hs k) (.fork C y))
        (gpwEv (gtiAg P G d Hs j) (.fork (gtiAg P G d Hs k) (.fork C y)) d) :=
  ⟨gtiObst_true hHs hd hC.eval hG.eval, gtoRefusal (gtoWindow_obstacle hHs hC hG hw)⟩

/-- **Safety certificate of the parent that refuses a good proposal.** -/
theorem gtoGoodRefusal_safe {P : GtiSch} {G d C y a : Tree} {Hs : List Tree}
    {k j n1 n2 nd : Nat} (hHs : gtiAll P Hs)
    (hC : Tree.EvalC C y a n1) (hG : Tree.EvalC G a Tree.ff n2)
    (hd : Tree.EvalC G d Tree.tt nd) (hw : gtoWindow P G d C y a Hs k j n1 n2) :
    gpwTrue P.Ax (gtiSafe G (gtiAg P G d Hs k) (.fork C y)) ∧
      gpwPrv P.Ax (gtoRefusalSafeCost P G d Hs j (gtiAg P G d Hs k) (.fork C y) nd)
        (gtiSafe G (gtiAg P G d Hs j) (.fork (gtiAg P G d Hs k) (.fork C y))) :=
  ⟨gtiObst_true hHs hd.eval hC.eval hG.eval,
    gtoRefusal_safe (gtoWindow_obstacle hHs hC hG hw) hd⟩

end Gat
end TreeCalculus

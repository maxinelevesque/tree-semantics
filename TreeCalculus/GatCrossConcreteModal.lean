/-
# Sized native modalities over each literal indexed scheme

**`gh14Sys`** supplies actual native certificates for every bounded-Löb
operation: necessitation uses the new recursive checker; distribution,
inner necessitation and both diagonal directions lift literal inherited
own certificates at their unchanged serialized grades. **`gh14LobDiag_run`**
exhibits the native diagonal's actual self-application in 43 steps.
**`gh14Incl_prv`** checks the one-way indexed inclusion law at its complete
stored size and explicit target-grade guard.

Not proved here. Heterogeneous cooperation needs the numerical inequalities
and actual indexed search adequacy; neither is assumed by this interface.
-/
import TreeCalculus.GatCrossConcreteSound

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gh14Prop (S : Tree) (i : Bool) : GpwProp where
  Sen := Tree
  imp := gpwImp
  Pf := gh14Prv S i
  mono := fun h p => gh14Prv_mono h p
  sz := Tree.size
  κI := 3
  szImp := fun φ ψ => by simp only [gpwImp,Tree.size];omega
  cMP := 5
  mp := gh14MP
  κK := 3
  axK := fun φ ψ => gh14Core (gbe14OwnInclude (gbsInclude (gpwPrv_K gpbAx φ ψ)))
  κS := 5
  axS := fun φ ψ χ => gh14Core (gbe14OwnInclude (gbsInclude (gpwPrv_S gpbAx φ ψ χ)))

def gh14Sys (S : Tree) (i : Bool) : GpwSys where
  toGpwProp := gh14Prop S i
  box := gh14Box S i
  B := gpwB
  B_mono := fun h => gpwB_mono h
  κB := (gh14SearchOf S i).size+8
  szBox := fun k φ => (gbe14OwnSys (gh14SearchOf S i)).szBox k φ
  κN := 6
  nec := by
    intro n k φ h hk
    have hn := gpwN_size k
    exact gh14Prv_mono (by (try simp only [gh14Prop,Nat.add_assoc] at *);omega) (gh14Nec h hk)
  κM := 11
  boxMono := by
    intro a b φ hab
    have ha := gpwN_size a
    have hb := gpwN_size b
    exact gh14Prv_mono (by (try simp only [gh14Prop,Nat.add_assoc] at *);omega) (gh14Core (gbe14OwnMono_prv (gh14SearchOf S i) φ hab))
  gD := 5
  κDi := 14
  dist := fun a b φ ψ => by
    have ha := gpwN_size a
    have hb := gpwN_size b
    have hc := gpwN_size (a+b+5)
    exact gh14Prv_mono (by (try simp only [gh14Prop,Nat.add_assoc] at *);omega) (gh14Core (gbe14OwnDist_prv (gh14SearchOf S i) a b φ ψ))
  gE := fun k => (gpwN k).size+6
  κE := 6
  gE_le := fun k => by have hn := gpwN_size k;omega
  κIn := 13
  intNec := fun k φ => by
    have ha := gpwN_size k
    have hb := gpwN_size (k+(gpwN k).size+6)
    exact gh14Prv_mono (by (try simp only [gh14Prop,Nat.add_assoc] at *);omega) (gh14Core (gbe14OwnInner_prv (gh14SearchOf S i) k φ))
  diag := gbe14OwnFix (gh14SearchOf S i)
  κL := 1000+10*((gh14SearchOf S i).size+gbe14OwnApplyT.size)
  szDiag := (gbe14OwnSys (gh14SearchOf S i)).szDiag
  κDg := gbe14OwnDiagCost (gh14SearchOf S i)
  diagFwd := fun a φ => gh14Core (gbe14OwnDiagFwd (gh14SearchOf S i) a φ)
  diagBwd := fun a φ => gh14Core (gbe14OwnDiagBwd (gh14SearchOf S i) a φ)

theorem gh14LobDiag_run (S : Tree) (i : Bool) (a : Nat) (ψ : Tree) :
    Tree.EvalC (gbe14OwnDiagA (gh14SearchOf S i) a ψ)
      (gbe14OwnDiagA (gh14SearchOf S i) a ψ) ((gh14Sys S i).diag a ψ) 43 :=
  gbe14OwnDiag_run (gh14SearchOf S i) a ψ

/-- The exact certificate for the cheap indexed inclusion law. -/
theorem gh14Incl_prv (S : Tree) (i j : Bool) (a b : Nat) (φ : Tree)
    (hg : 2*a+2*(gpwN a).size+φ.size+30≤b) :
    gh14Prv S i ((gh14Incl j (gpwN a) (gpwN b) φ).size)
      (gpwImp (gh14Box S j a φ) (gh14Box S i b φ)) := by
  have hc : gh14InclC S i (gh14Incl j (gpwN a) (gpwN b) φ)
      (.fork (gh14Index j) (.fork (gpwN a) (.fork (gpwN b) φ))) =
      some (gpwImp (gh14Box S j a φ) (gh14Box S i b φ),
        (gh14Incl j (gpwN a) (gpwN b) φ).size) := by
    simp [gh14InclC,gh14Decode_index,gpwVal_N,hg,gh14Box]
  exact ⟨_,_,.incl hc,Nat.le_refl _⟩

theorem gh14Incl_size (j : Bool) (a b φ : Tree) :
    (gh14Incl j a b φ).size=(gh14Index j).size+a.size+b.size+φ.size+9 := by
  simp only [gh14Incl,gh14InclTag,Tree.size]
  omega

end Gat
end TreeCalculus

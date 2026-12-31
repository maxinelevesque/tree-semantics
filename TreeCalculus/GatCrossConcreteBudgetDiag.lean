/-
# One inhabited budget pair for diagonal directions and actual cooperation

**`gh14Mut_budgets`** places all four checked mutual-diagonal directions
inside the very same unequal budgets `8*a` and `a` used by the two actual
FairBots. **`gh14AtFullThreshold`** exhibits one closed pair satisfying
these directions, the literal 79-step self-application, and both actual
cooperative runs. The extra threshold pays for the complete diagonal and
projection code as well as the previously charged bot and search code.

Not proved here. This retains the mutual-pair alternative; no single
conjunction Henkin sentence, greatest fixed point or feasible search
runtime is asserted.
-/
import TreeCalculus.GatCrossConcreteExamples

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gh14DiagConstant (S : Tree) : Nat :=
  100000*((gh14SearchOf S false).size+(gh14SearchOf S true).size
    +gbe14OwnApplyT.size+Tree.fstT.size+Tree.sndT.size+100)+100000000

def gh14FullThreshold (S : Tree) : Nat :=
  gh14Threshold S+(2*gh14DiagConstant S+gfbSqOf 100000)

/-- These are the four literal object directions, at the actual agent budgets. -/
def gh14MutFits (S : Tree) (a : Nat) : Prop :=
  gh14Prv S false (8*a)
    (gpwImp (gh14Box S false (8*a) (gh14Mut1 S (8*a) a)) (gh14Mut0 S (8*a) a)) ∧
  gh14Prv S false (8*a)
    (gpwImp (gh14Mut0 S (8*a) a) (gh14Box S false (8*a) (gh14Mut1 S (8*a) a))) ∧
  gh14Prv S true a
    (gpwImp (gh14Box S true a (gh14Mut0 S (8*a) a)) (gh14Mut1 S (8*a) a)) ∧
  gh14Prv S true a
    (gpwImp (gh14Mut1 S (8*a) a) (gh14Box S true a (gh14Mut0 S (8*a) a)))

theorem gh14Comp_size (f x : Tree) : (gfbComp f x).size=f.size+x.size+4 := by
  simp only [gfbComp,Tree.size]
  omega

/-- Full diagonal and projection prices, with every size a natural parameter. -/
theorem gh14NatDiagPrice {sf st ap ft sd n n8 b cf ct d cl cr : Nat}
    (hn : n≤b) (hn8 : n8≤b+6)
    (hf : cf=sf+n8+ap+9) (ht : ct=st+n+ap+9)
    (hd : d≤1000*(cf+ct+ft+sd+1))
    (hl : cl=sd+d+4) (hr : cr=ft+d+4) :
    (87+n8+cl+d+15≤100000*(sf+st+ap+ft+sd+100)+100000000+100000*b) ∧
    (84+n+cr+d+15≤100000*(sf+st+ap+ft+sd+100)+100000000+100000*b) := by
  omega

theorem gh14NatPieces {x y z a : Nat} (h : x+(y+z)≤a) : x≤a ∧ y≤a ∧ z≤a := by
  omega

theorem gh14NatDiagBudget {a sf st ap ft sd b : Nat}
    (h1 : 2*(100000*(sf+st+ap+ft+sd+100)+100000000)≤a)
    (h2 : 2*100000*b≤a) :
    1≤a ∧ 100000*(sf+st+ap+ft+sd+100)+100000000+100000*b≤a := by
  constructor
  · omega
  · exact gfbHalf h1 (by simpa only [Nat.mul_assoc] using h2)

theorem gh14NatOct (a : Nat) : a≤8*a := by omega

theorem gh14NatPriceStep (x : Nat) : x+14≤x+15 := by omega

theorem gh14NatStrictOct {a : Nat} (ha : 0<a) : a<8*a := by omega

/-- The additional threshold has a nonempty upward-closed domain. -/
theorem gh14DiagBudget_of (S : Tree) (a : Nat) (ha : gh14FullThreshold S≤a) :
    gh14Threshold S≤a ∧ 1≤a ∧ gh14DiagConstant S+100000*gpwB a≤a := by
  have hp := gh14NatPieces (show gh14Threshold S+(2*gh14DiagConstant S+gfbSqOf 100000)≤a from ha)
  obtain ⟨hbase,hc,hsq⟩ := hp
  have hlog : 2*100000*gpwB a≤a := gfbLogThr hsq
  have hd := gh14NatDiagBudget hc hlog
  exact ⟨hbase,hd.1,hd.2⟩

/-- Both schemes find both actual diagonal directions inside their respective budgets. -/
theorem gh14Mut_budgets (S : Tree) (a : Nat) (ha : gh14FullThreshold S≤a) : gh14MutFits S a := by
  obtain ⟨_,hpos,hbudget⟩ := gh14DiagBudget_of S a ha
  have hn := gpwN_size a
  have hn8 := gpwN_size (8*a)
  rw [gh14B_oct hpos] at hn8
  have hp := gh14NatDiagPrice hn hn8
    (gbe14OwnComputed_size (gh14SearchOf S false) (gpwN (8*a)))
    (gbe14OwnComputed_size (gh14SearchOf S true) (gpwN a))
    (gh14MutD_size S (8*a) a)
    (gh14Comp_size Tree.sndT (gh14MutD S (8*a) a))
    (gh14Comp_size Tree.fstT (gh14MutD S (8*a) a))
  have hl : 87+(gpwN (8*a)).size+(gfbComp Tree.sndT (gh14MutD S (8*a) a)).size
      +(gh14MutD S (8*a) a).size+15≤8*a :=
    Nat.le_trans (Nat.le_trans hp.1 hbudget) (gh14NatOct a)
  have hr : 84+(gpwN a).size+(gfbComp Tree.fstT (gh14MutD S (8*a) a)).size
      +(gh14MutD S (8*a) a).size+15≤a := Nat.le_trans hp.2 hbudget
  obtain ⟨h0f,h0b,h1f,h1b⟩ := gh14Mut_directions S (8*a) a
  exact ⟨gh14Prv_mono (Nat.le_trans (gh14NatPriceStep _) hl) h0f,
    gh14Prv_mono hl h0b,
    gh14Prv_mono (Nat.le_trans (gh14NatPriceStep _) hr) h1f,
    gh14Prv_mono hr h1b⟩

/-- A single closed inhabited witness for the diagonal and actual heterogeneous bots. -/
theorem gh14AtFullThreshold :
    let a := gh14FullThreshold gh14SearchT
    0<a ∧ a<8*a ∧
    Tree.EvalC (gh14MutD gh14SearchT (8*a) a) (gh14MutD gh14SearchT (8*a) a)
      (.fork (gh14Mut0 gh14SearchT (8*a) a) (gh14Mut1 gh14SearchT (8*a) a)) 79 ∧
    gh14MutFits gh14SearchT a ∧
    Tree.Eval (gh14Left gh14SearchT a) (gh14Right gh14SearchT a) Tree.tt ∧
    Tree.Eval (gh14Right gh14SearchT a) (gh14Left gh14SearchT a) Tree.tt := by
  dsimp only
  have hbudget := gh14DiagBudget_of gh14SearchT (gh14FullThreshold gh14SearchT) (Nat.le_refl _)
  have hpos : 0<gh14FullThreshold gh14SearchT := hbudget.2.1
  have hlt : gh14FullThreshold gh14SearchT<8*gh14FullThreshold gh14SearchT :=
    gh14NatStrictOct hpos
  have hb := gh14Big_of gh14SearchT (gh14FullThreshold gh14SearchT) hbudget.1
  obtain ⟨hl,hr⟩ := gh14Cooperate (gh14FullThreshold gh14SearchT) hb
  exact ⟨hpos,hlt,gh14Mut_run gh14SearchT _ _,
    gh14Mut_budgets gh14SearchT _ (Nat.le_refl _),hl,hr⟩

end Gat
end TreeCalculus

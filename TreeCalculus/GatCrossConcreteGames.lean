/-
# Actual heterogeneous cooperation at unequal exhibited budgets

**`gh14CooperativeCertificates`** derives the two certificates actually
searched by the two schemes, at budgets `8*a` and `a`. The true scheme
reflects the false scheme's small inclusion certificate before bounded
Löb; the final transfer back to false is another explicit foreign
quotation/reflection. **`gh14Cooperate`** converts those certificates into
actual closed bot runs. **`gh14Big_of`** and **`gh14AtThreshold`** exhibit an
inhabited upward-closed numerical domain, including every literal code
size and all quotation and reflection costs.

Not proved here. No runtime feasibility or greatest-fixed-point common
knowledge follows. The separate diagonal module gives a mutual pair,
rather than a single conjunction Henkin sentence.
-/
import TreeCalculus.GatCrossConcreteBots
import TreeCalculus.GatCrossConcreteDiagonal

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gh14Left (S : Tree) (a : Nat) : Tree := gh14Bot S false (8*a)
def gh14Right (S : Tree) (a : Nat) : Tree := gh14Bot S true a

def gh14A (S : Tree) (a : Nat) : Tree := gpwEv (gh14Left S a) (gh14Right S a) Tree.tt
def gh14B (S : Tree) (a : Nat) : Tree := gpwEv (gh14Right S a) (gh14Left S a) Tree.tt

def gh14K (S : Tree) : Nat := gpwK (gh14Sys S true)

def gh14ClauseCost (S : Tree) (a : Nat) : Nat :=
  100000*((gh14Left S a).size+(gh14Right S a).size)
  +1000*((gh14SearchOf S false).size+(gh14SearchOf S true).size)
  +1000*gpwB a+10000000

def gh14ResultCost (S : Tree) (a : Nat) : Nat :=
  4*gh14ClauseCost S a+2400*((gh14Left S a).size+(gh14Right S a).size+7)
  +2600*gpwB a+420*gh14K S

def gh14Big (S : Tree) (a : Nat) : Prop :=
  1000000000*((gh14Left S a).size+(gh14Right S a).size+gpwB a
    +(gh14SearchOf S false).size+(gh14SearchOf S true).size+gh14K S+1)
    +1000000000000≤a

theorem gh14Ev_size (f x : Tree) : (gpwEv f x Tree.tt).size=f.size+x.size+7 := by
  simp only [gpwEv,Tree.size,Tree.tt]
  omega

theorem gh14B_oct {a : Nat} (ha : 1≤a) : gpwB (8*a)=gpwB a+6 := by
  have he : 8*a=2*(2*(2*a)) := by omega
  rw [he,gfbB_double (show 1≤2*(2*a) by omega),
    gfbB_double (show 1≤2*a by omega),gfbB_double ha]

/-- Arithmetic over opaque code sizes, before substituting the actual self-knot. -/
theorem gh14NatBudget {a f g b sf st c : Nat}
    (h : 1000000000*(f+g+b+sf+st+c+1)+1000000000000≤a) :
    1≤a ∧ 2*a+2*b+(f+g+7)+30≤8*a ∧
    6*(100000*(f+g)+1000*(sf+st)+1000*b+10000000)
      +1770*((f+g+7)+(f+g+7))+1890*(b+b)+640*c≤a ∧
    4*(100000*(f+g)+1000*(sf+st)+1000*b+10000000)
      +2400*(f+g+7)+2600*b+420*c≤a ∧
    6*(4*(100000*(f+g)+1000*(sf+st)+1000*b+10000000)
      +2400*(f+g+7)+2600*b+420*c)+(f+g+7)+32≤8*a := by
  omega

/-- Complete bridge/clause accounting on opaque natural sizes. -/
theorem gh14NatClause {f g b sf st n n8 idx asz bsz u v z ic : Nat}
    (hn : n≤b) (hn8 : n8≤b+6) (hi : idx≤2)
    (ha : asz=f+g+7) (hb : bsz=g+f+7)
    (hI : ic=idx+n+n8+bsz+9) (hu : u=st+n+bsz+8)
    (hv : v=sf+n8+bsz+8) (hz : z=u+v+3) :
    6*ic+z+32+(10000*f+10000*g+1000000)+2*u+2*v+2*asz+26≤
      100000*(f+g)+1000*(sf+st)+1000*b+10000000 := by
  omega

theorem gh14NatClause_right (f g b sf st : Nat) :
    10000*g+10000*f+1000000≤100000*(f+g)+1000*(sf+st)+1000*b+10000000 := by
  omega

theorem gh14Imp_size (φ ψ : Tree) : (gpwImp φ ψ).size=φ.size+ψ.size+3 := by
  simp only [gpwImp,Tree.size]
  omega

/-- All four modal thresholds and both small result prices use natural parameters only. -/
theorem gh14NatRobustPrices {a m f g b c asz bsz : Nat}
    (ha : asz=f+g+7) (hb : bsz=g+f+7)
    (h : 6*m+1770*((f+g+7)+(f+g+7))+1890*(b+b)+640*c≤a) :
    (2*m+2*m+1760*(asz+bsz)+1880*(b+b)+620*c≤a) ∧
    (2*m+3*m+1770*(asz+bsz)+1890*(b+b)+640*c≤a) ∧
    (2*m+2*m+1760*(bsz+asz)+1880*(b+b)+620*c≤a) ∧
    (2*m+3*m+1770*(bsz+asz)+1890*(b+b)+640*c≤a) ∧
    (2*m+2*m+1200*(asz+bsz)+1300*(b+b)+420*c≤
      4*m+2400*(f+g+7)+2600*b+420*c) ∧
    (2*m+2*m+1200*(bsz+asz)+1300*(b+b)+420*c≤
      4*m+2400*(f+g+7)+2600*b+420*c) := by
  omega

theorem gh14NatTransfer {t k n bsz f g a : Nat}
    (ht : t≤2*k+2*n+bsz+30) (hn : n≤2*k+1) (hb : bsz=g+f+7)
    (hk : 6*k+(f+g+7)+32≤8*a) : t≤8*a := by
  omega

/-- The foreign inclusion law has a literal checked reflective transfer. -/
theorem gh14ForeignBridge (S : Tree) (a : Nat)
    (hg : 2*a+2*(gpwN a).size+(gh14B S a).size+30≤8*a) :
    let L := gpwImp (gh14Box S true a (gh14B S a)) (gh14Box S false (8*a) (gh14B S a))
    let k := (gh14Incl true (gpwN a) (gpwN (8*a)) (gh14B S a)).size
    ∃ p c, gh14R S false p L c ∧ c≤k ∧
      gh14R S true (gh14TransferP false k L p) L (gh14TransferP false k L p).size ∧
      (gh14TransferP false k L p).size≤6*k+L.size+32 := by
  dsimp only
  obtain ⟨p,c,hp,hc⟩ := gh14Incl_prv S false true a (8*a) (gh14B S a) hg
  refine ⟨p,c,hp,hc,gh14Transfer_checked hp hc,?_⟩
  have ht := gh14Transfer_size hp hc
  have hn := gh14Numeral_linear (gh14Incl true (gpwN a) (gpwN (8*a)) (gh14B S a)).size
  omega

/-- The native true modality receives the actual foreign-reflected bridge. -/
theorem gh14Clauses (S : Tree) (a : Nat) (hb : gh14Big S a) :
    gh14Prv S true (gh14ClauseCost S a)
      (gpwImp (gh14Box S true a (gh14B S a)) (gh14A S a)) ∧
    gh14Prv S true (gh14ClauseCost S a)
      (gpwImp (gh14Box S true a (gh14A S a)) (gh14B S a)) := by
  have hraw := hb
  unfold gh14Big at hraw
  obtain ⟨hpos,hguard,_,_,_⟩ := gh14NatBudget hraw
  have h8 := gh14B_oct hpos
  have hn := gpwN_size a
  have hn8 := gpwN_size (8*a)
  have hAs := gh14Ev_size (gh14Left S a) (gh14Right S a)
  have hBs := gh14Ev_size (gh14Right S a) (gh14Left S a)
  change (gh14A S a).size=_ at hAs
  change (gh14B S a).size=_ at hBs
  have hg : 2*a+2*(gpwN a).size+(gh14B S a).size+30≤8*a := by omega
  obtain ⟨p,c,hp,hc,hpt,hprice⟩ := gh14ForeignBridge S a hg
  have hbridge : gh14Prv S true
      (6*(gh14Incl true (gpwN a) (gpwN (8*a)) (gh14B S a)).size
        +(gpwImp (gh14Box S true a (gh14B S a)) (gh14Box S false (8*a) (gh14B S a))).size+32)
      (gpwImp (gh14Box S true a (gh14B S a)) (gh14Box S false (8*a) (gh14B S a))) :=
    ⟨_,_,hpt,hprice⟩
  have hl := gh14Bot_defC S true false (8*a) (gh14Right S a)
  have hr := gh14Bot_defC S true true a (gh14Left S a)
  change gh14Prv S true (10000*(gh14Left S a).size+10000*(gh14Right S a).size+1000000)
    (gpwImp (gh14Box S false (8*a) (gh14B S a)) (gh14A S a)) at hl
  change gh14Prv S true (10000*(gh14Right S a).size+10000*(gh14Left S a).size+1000000)
    (gpwImp (gh14Box S true a (gh14A S a)) (gh14B S a)) at hr
  have hsyl := gh14Syl hbridge hl
  rw [h8] at hn8
  have hcost := gh14NatClause hn hn8 (gh14Index_size true) hAs hBs
    (gh14Incl_size true (gpwN a) (gpwN (8*a)) (gh14B S a))
    (gh14Box_size S true a (gh14B S a))
    (gh14Box_size S false (8*a) (gh14B S a))
    (gh14Imp_size (gh14Box S true a (gh14B S a)) (gh14Box S false (8*a) (gh14B S a)))
  exact ⟨gh14Prv_mono hcost hsyl,
    gh14Prv_mono (gh14NatClause_right _ _ _ _ _) hr⟩

/-- Both own searched certificates, with the final foreign transfer fully priced. -/
theorem gh14CooperativeCertificates (S : Tree) (a : Nat) (hb : gh14Big S a) :
    gh14Prv S true a (gh14A S a) ∧ gh14Prv S false (8*a) (gh14B S a) ∧
    ∃ p c, gh14R S true p (gh14B S a) c ∧ c≤gh14ResultCost S a ∧
      gh14R S false (gh14TransferP true (gh14ResultCost S a) (gh14B S a) p)
        (gh14B S a) (gh14TransferP true (gh14ResultCost S a) (gh14B S a) p).size ∧
      (gh14TransferP true (gh14ResultCost S a) (gh14B S a) p).size≤8*a := by
  have hraw := hb
  unfold gh14Big at hraw
  obtain ⟨_,_,hrob,hresult,htransfer⟩ := gh14NatBudget hraw
  obtain ⟨hA,hB⟩ := gh14Clauses S a hb
  have hAs := gh14Ev_size (gh14Left S a) (gh14Right S a)
  have hBs := gh14Ev_size (gh14Right S a) (gh14Left S a)
  change (gh14A S a).size=_ at hAs
  change (gh14B S a).size=_ at hBs
  obtain ⟨hLA,hKA,hLB,hKB,hPA,hPB⟩ := gh14NatRobustPrices hAs hBs
    (m := gh14ClauseCost S a) (c := gh14K S) hrob
  have pA := gh14Robust hA hB hLA hKA
  have pB := gh14Robust hB hA hLB hKB
  have pA' : gh14Prv S true (gh14ResultCost S a) (gh14A S a) := gh14Prv_mono hPA pA
  have pB' : gh14Prv S true (gh14ResultCost S a) (gh14B S a) := gh14Prv_mono hPB pB
  have hsmall : gh14ResultCost S a≤a := hresult
  obtain ⟨p,c,hp,hc⟩ := pB'
  have ht := gh14Transfer_checked (i := false) hp hc
  have hs := gh14Transfer_size hp hc
  have hn := gh14Numeral_linear (gh14ResultCost S a)
  have he : (gh14TransferP true (gh14ResultCost S a) (gh14B S a) p).size≤8*a :=
    gh14NatTransfer hs hn hBs htransfer
  exact ⟨gh14Prv_mono hsmall pA',⟨_,_,ht,he⟩,p,c,hp,hc,ht,he⟩

/-- Actual closed heterogeneous agents cooperate using different search trees and budgets. -/
theorem gh14Cooperate (a : Nat) (hb : gh14Big gh14SearchT a) :
    Tree.Eval (gh14Left gh14SearchT a) (gh14Right gh14SearchT a) Tree.tt ∧
    Tree.Eval (gh14Right gh14SearchT a) (gh14Left gh14SearchT a) Tree.tt := by
  obtain ⟨ha,hb,_⟩ := gh14CooperativeCertificates gh14SearchT a hb
  exact ⟨(gh14Bot_coop_iff false (8*a) _).2 hb,(gh14Bot_coop_iff true a _).2 ha⟩

/-- All fixed code costs remain literal parameters in the numerical threshold. -/
def gh14Threshold (S : Tree) : Nat :=
  2*(1000000000*(gh14BotC S false+gh14BotC S true+12
    +(gh14SearchOf S false).size+(gh14SearchOf S true).size+gh14K S+1)+1000000000000)
    +gfbSqOf 5000000000

theorem gh14NatThreshold {a f g b sf st c fc gc n n8 : Nat}
    (h1 : 2*(1000000000*(fc+gc+12+sf+st+c+1)+1000000000000)≤a)
    (h2 : 2*5000000000*b≤a) (hf : f=fc+2*n8) (hg : g=gc+2*n)
    (hn : n≤b) (hn8 : n8≤b+6) :
    1000000000*(f+g+b+sf+st+c+1)+1000000000000≤a := by
  have hsum : f+g+b+sf+st+c+1≤fc+gc+12+sf+st+c+1+5*b := by
    clear h1 h2
    omega
  have hmul := Nat.add_le_add_right (Nat.mul_le_mul_left 1000000000 hsum) 1000000000000
  have hh := gfbHalf h1 (show 2*(5000000000*b)≤a by
    simpa only [Nat.mul_assoc] using h2)
  apply Nat.le_trans hmul
  have he : 1000000000*(fc+gc+12+sf+st+c+1+5*b)+1000000000000=
      (1000000000*(fc+gc+12+sf+st+c+1)+1000000000000)+5000000000*b := by
    rw [Nat.mul_add]
    have hm : 1000000000*(5*b)=5000000000*b := by rw [← Nat.mul_assoc]
    rw [hm]
    ac_rfl
  rw [he]
  exact hh

/-- Every budget above an explicit inhabited threshold satisfies all prices. -/
theorem gh14Big_of (S : Tree) (a : Nat) (ha : gh14Threshold S≤a) : gh14Big S a := by
  have h1 : 2*(1000000000*(gh14BotC S false+gh14BotC S true+12
      +(gh14SearchOf S false).size+(gh14SearchOf S true).size+gh14K S+1)+1000000000000)≤a :=
    Nat.le_trans (Nat.le_add_right _ _) ha
  have h2 : 2*5000000000*gpwB a≤a :=
    gfbLogThr (Nat.le_trans (Nat.le_add_left _ _) ha)
  have hpos : 1≤a := by omega
  have h8 := gh14B_oct hpos
  have hf := gh14Bot_size S false (8*a)
  have hg := gh14Bot_size S true a
  have hn := gpwN_size a
  have hn8 := gpwN_size (8*a)
  unfold gh14Big gh14Left gh14Right
  exact gh14NatThreshold h1 h2 hf hg hn (by omega)

/-- One concrete unequal budget pair, with both literal schemes and all code prices included. -/
theorem gh14AtThreshold :
    0<gh14Threshold gh14SearchT ∧ gh14Threshold gh14SearchT<8*gh14Threshold gh14SearchT ∧
    Tree.Eval (gh14Left gh14SearchT (gh14Threshold gh14SearchT))
      (gh14Right gh14SearchT (gh14Threshold gh14SearchT)) Tree.tt ∧
    Tree.Eval (gh14Right gh14SearchT (gh14Threshold gh14SearchT))
      (gh14Left gh14SearchT (gh14Threshold gh14SearchT)) Tree.tt := by
  have hb := gh14Big_of gh14SearchT (gh14Threshold gh14SearchT) (Nat.le_refl _)
  have hp : 0<gh14Threshold gh14SearchT := by unfold gh14Big at hb;omega
  obtain ⟨hl,hr⟩ := gh14Cooperate (gh14Threshold gh14SearchT) hb
  exact ⟨hp,by omega,hl,hr⟩

end Gat
end TreeCalculus

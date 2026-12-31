/-
# The own-search sixteen-cell table at an explicit nonempty threshold

The bots here search the separate own checker. PrudentBot's second query
carries its own bounded consistency premise. Old `gpwBx`, original-S₁ bare
self-play and the frozen-extension bots retain their separate meanings.
Object cooperation and defection clauses feed bounded Löb; no expensive
reflection proof is inserted into those hypotheses.

**`gbe14OwnTable`** proves all sixteen DB/CB/FairBot/PrudentBot evaluation
cells for every `k ≥ gbe14OwnThr`. **`gbe14OwnBig_of`** verifies the explicit
threshold, and **`gbe14OwnAtThreshold`** instantiates actual cooperation and
defection at that budget. **`gbe14OwnConDB`** is a checked consistency-to-
defection object theorem; **`gbe14OwnPB_self_of`** and
**`gbe14OwnMutual_of`** use actual object diagonal/modal certificates.

Not proved here. The original bare bot's equal-budget diagonal is not
settled by this new-system table, and no runtime feasibility is claimed.
-/
import TreeCalculus.GatBoundConExecOwnPrudent

namespace TreeCalculus
namespace Gat

theorem gbe14OwnB_quad {k : Nat} (hk : 1 ≤ k) : gpwB (4*k) = gpwB k+4 := by
  have he : 4*k = 2*(2*k) := by omega
  rw [he,gfbB_double (show 1 ≤ 2*k by omega),gfbB_double hk]

def gbe14OwnK : Nat := gpwK (gbe14OwnSys gbe14OwnSearchT)

/-- Refuting a proved-false claim under own bounded consistency. -/
theorem gbe14OwnRefute {f x : Tree} {m j K : Nat}
    (hm : gbe14OwnPrv gbe14OwnSearchT m (gpwEv f x Tree.ff))
    (hK : m+5*(f.size+x.size)+20100+j+5 ≤ K) :
    gbe14OwnPrv gbe14OwnSearchT
      (m+1000*(f.size+x.size)+1000*gpwB K+1000*gbe14OwnSearchT.size+1000000)
      (gpwImp (gbe14OwnCon gbe14OwnSearchT K)
        (gpwImp (gbe14OwnBox gbe14OwnSearchT j (gpwEv f x Tree.tt)) .leaf)) := by
  have r4 := gbe14OwnInclude (S := gbe14OwnSearchT) (gbsInclude (gpbAx_R4 f x .leaf))
  have p1 := gbe14OwnPerm r4 hm
  let M1 := m+5*(f.size+x.size)+20100
  have p1' : gbe14OwnPrv gbe14OwnSearchT M1 (gpwImp (gpwEv f x Tree.tt) .leaf) :=
    gbe14OwnPrv_mono (by simp only [M1,gpwEv,Tree.size,Tree.tt,Tree.ff]; omega) p1
  have p2 := gbe14OwnNec_prv p1' (Nat.le_refl M1)
  have p3 := gbe14OwnDist_prv gbe14OwnSearchT M1 j (gpwEv f x Tree.tt) .leaf
  have p4 := gbe14OwnPrv_mp p3 p2
  have p5 := gbe14OwnMono_prv gbe14OwnSearchT (a := M1+j+5) (b := K) .leaf (by dsimp [M1]; omega)
  have p6 := gbe14OwnSyl p4 p5
  have p7 := gbe14OwnSuf .leaf p6
  have b1 := gpwN_size M1
  have b2 := gpwN_size j
  have b3 := gpwN_size (M1+j+5)
  have b4 := gpwN_size K
  have c1 := gpwB_mono (show M1 ≤ K by dsimp [M1]; omega)
  have c2 := gpwB_mono (show j ≤ K by omega)
  have c3 := gpwB_mono (show M1+j+5 ≤ K by dsimp [M1]; omega)
  refine gbe14OwnPrv_mono ?_ p7
  simp only [gbe14OwnBox,gbe14OwnQ,gpwEv,Tree.size,Tree.tt]
  omega

/-- An actual checked own-consistency-to-defection certificate. -/
theorem gbe14OwnConDB (X : Tree) {j m K : Nat}
    (hX : gbe14OwnPrv gbe14OwnSearchT m
      (gpwImp (gpwImp (gbe14OwnBox gbe14OwnSearchT j (gpwEv gfbDB X Tree.tt)) .leaf)
        (gpwEv X gfbDB Tree.ff)))
    (hK : 6*X.size+20147+j ≤ K) :
    gbe14OwnPrv gbe14OwnSearchT
      (m+2000*X.size+2000*gpwB K+2000*gbe14OwnSearchT.size+2000000)
      (gpwImp (gbe14OwnCon gbe14OwnSearchT K) (gpwEv X gfbDB Tree.ff)) := by
  have hr : gbe14OwnPrv gbe14OwnSearchT (X.size+12) (gpwEv gfbDB X Tree.ff) := by
    have h := gbe14OwnRun (Tree.EvalC.k Tree.ff X)
    exact gbe14OwnPrv_mono (by simp only [Tree.size,Tree.ff]; omega) h
  have r := gbe14OwnRefute hr (j := j) (K := K) (by simp only [gfbDB,Tree.size,Tree.ff]; omega)
  have s := gbe14OwnSyl r hX
  have b1 := gpwN_size j
  have b2 := gpwN_size K
  have hb := gpwB_mono (show j ≤ K by omega)
  refine gbe14OwnPrv_mono ?_ s
  simp only [gbe14OwnCon,gbe14OwnBox,gbe14OwnQ,gpwEv,gpwImp,gfbDB,Tree.size,Tree.tt,Tree.ff]
  omega

def gbe14OwnBig (k : Nat) : Prop :=
  1000000*((gbe14OPPB k).size+(gbe14OwnF k).size+gpwB k)
    +1000000*(gbe14OwnSearchT.size+gbe14OwnK+1)+1000000000 ≤ k

/-- Sized Löb specialized before substituting the large literal own-search code. -/
theorem gbe14OwnLob {S ψ : Tree} {k m : Nat}
    (h : gbe14OwnPrv S m (gpwImp (gbe14OwnBox S k ψ) ψ))
    (hk : 2*m+1700*ψ.size+1800*gpwB k+500*gpwK (gbe14OwnSys S) ≤ k) :
    gbe14OwnPrv S (2*m+1100*ψ.size+1200*gpwB k+300*gpwK (gbe14OwnSys S)) ψ :=
  gpwLob (gbe14OwnSys S) h hk

/-- The mutual modal contract, normalized with an abstract code parameter. -/
theorem gbe14OwnRobust {S A B : Tree} {k mA mB : Nat}
    (hA : gbe14OwnPrv S mA (gpwImp (gbe14OwnBox S k B) A))
    (hB : gbe14OwnPrv S mB (gpwImp (gbe14OwnBox S k A) B))
    (hk : 3*mA+3*mB+1770*(A.size+B.size)+1890*(gpwB k+gpwB k)
      +640*gpwK (gbe14OwnSys S) ≤ k) :
    (∃ n, gbe14OwnPrv S n A) ∧ ∃ n, gbe14OwnPrv S n B :=
  gpwRobust_both (gbe14OwnSys S) hA hB hk hk

/-- Evaluation-sentence size, with tree parameters kept abstract. -/
theorem gbe14OwnEv_tt_size (f x : Tree) : (gpwEv f x Tree.tt).size = f.size+x.size+7 := by
  simp only [gpwEv,Tree.size,Tree.tt]
  omega

/-- All game-budget arithmetic over opaque natural code and sentence sizes. -/
theorem gbe14OwnNatBudget {k p f b s c : Nat}
    (hk : 1000000*(p+f+b)+1000000*(s+c+1)+1000000000 ≤ k) :
    1 ≤ k ∧
    6*p+20147+k ≤ 4*k ∧ 6*f+20147+k ≤ 4*k ∧
    12000*p+2000*b+2000*s+4000000 ≤ k ∧
    12000*f+2000*b+2000*s+4000000 ≤ k ∧
    2*(40000*p+40000*p+4000*b+4000*s+8000000)+1700*(2*p+7)+1800*b+500*c ≤ k ∧
    2*(10000*f+10000*f+1000000)+1700*(2*f+7)+1800*b+500*c ≤ k ∧
    3*(40000*p+40000*f+4000*b+4000*s+8000000)
      +3*(10000*f+10000*p+1000000)+1770*((p+f+7)+(p+f+7))
      +1890*(b+b)+640*c ≤ k := by
  omega

/-- The actual constant DefectBot has three stored nodes. -/
theorem gbe14OwnDB_size : gfbDB.size = 3 := rfl

/-- Pricing the consistency-to-DB clause after `B(4k)=B(k)+4`. -/
theorem gbe14OwnNatConCost {p s b b4 d : Nat} (h4 : b4=b+4) (hd : d ≤ 10) :
    (10000*p+10000*d+1000000)+2000*p+2000*b4+2000*s+2000000 ≤
      12000*p+2000*b+2000*s+4000000 := by
  omega

/-- Eliminating the second boxed hypothesis using a cheap checked consistency
clause. All code and bot trees remain parameters while pricing the certificate. -/
theorem gbe14OwnClause_elim {S P Y : Tree} (k K : Nat)
    (h4 : gpwB K = gpwB k+4)
    (hg : 12000*Y.size+2000*gpwB k+2000*S.size+4000000 ≤ k)
    (hc : gbe14OwnPrv S (10000*P.size+10000*Y.size+1000000)
      (gpwImp (gbe14OwnBox S k (gpwEv Y P Tree.tt))
        (gpwImp (gbe14OwnBox S k (gpwImp (gbe14OwnCon S K) (gpwEv Y gfbDB Tree.ff)))
          (gpwEv P Y Tree.tt))))
    (hd : gbe14OwnPrv S (12000*Y.size+2000*gpwB k+2000*S.size+4000000)
      (gpwImp (gbe14OwnCon S K) (gpwEv Y gfbDB Tree.ff))) :
    gbe14OwnPrv S (40000*P.size+40000*Y.size+4000*gpwB k+4000*S.size+8000000)
      (gpwImp (gbe14OwnBox S k (gpwEv Y P Tree.tt)) (gpwEv P Y Tree.tt)) := by
  have n := gbe14OwnNec_prv hd hg
  have d := gbe14OwnPerm hc n
  have b1 := gpwN_size k
  have b2 := gpwN_size K
  refine gbe14OwnPrv_mono ?_ d
  simp only [gbe14OwnCon,gbe14OwnBox,gbe14OwnQ,gpwEv,gpwImp,gfbDB,Tree.size,Tree.tt,Tree.ff]
  omega

/-- Own PrudentBot self-cooperation by bounded Löb on its cheap defining clause. -/
theorem gbe14OwnPB_self_of (k : Nat) (hk : gbe14OwnBig k) :
    Tree.Eval (gbe14OPPB k) (gbe14OPPB k) Tree.tt := by
  have hraw : 1000000*((gbe14OPP k k (4*k)).size+(gbe14OwnF k).size+gpwB k)
      +1000000*(gbe14OwnSearchT.size+gbe14OwnK+1)+1000000000 ≤ k := by
    simpa only [gbe14OwnBig,gbe14OPPB] using hk
  obtain ⟨hpos,hguardP,hguardF,hnecP,hnecF,hLobP,hLobF,hMut⟩ := gbe14OwnNatBudget hraw
  have h4 := gbe14OwnB_quad hpos
  have c := gbe14OwnConDB (gbe14OPP k k (4*k))
    (gbe14OPP_defD1 k k (4*k) gfbDB) (j := k) (K := 4*k)
    hguardP
  have c' : gbe14OwnPrv gbe14OwnSearchT
      (12000*(gbe14OPP k k (4*k)).size+2000*gpwB k+2000*gbe14OwnSearchT.size+4000000)
      (gpwImp (gbe14OwnCon gbe14OwnSearchT (4*k)) (gpwEv (gbe14OPP k k (4*k)) gfbDB Tree.ff)) :=
    gbe14OwnPrv_mono (gbe14OwnNatConCost h4 (show gfbDB.size ≤ 10 by decide +kernel)) c
  let M := 40000*(gbe14OPP k k (4*k)).size+40000*(gbe14OPP k k (4*k)).size
    +4000*gpwB k+4000*gbe14OwnSearchT.size+8000000
  have d' : gbe14OwnPrv gbe14OwnSearchT M
      (gpwImp (gbe14OwnBox gbe14OwnSearchT k
        (gpwEv (gbe14OPP k k (4*k)) (gbe14OPP k k (4*k)) Tree.tt))
        (gpwEv (gbe14OPP k k (4*k)) (gbe14OPP k k (4*k)) Tree.tt)) :=
    gbe14OwnClause_elim k (4*k) h4 hnecP (gbe14OPP_defC k k (4*k) (gbe14OPP k k (4*k))) c'
  have he : (gpwEv (gbe14OPP k k (4*k)) (gbe14OPP k k (4*k)) Tree.tt).size =
      2*(gbe14OPP k k (4*k)).size+7 := by
    simpa only [Nat.two_mul] using gbe14OwnEv_tt_size (gbe14OPP k k (4*k)) (gbe14OPP k k (4*k))
  have L := gbe14OwnLob d' (by
    simpa only [M,he,gbe14OwnK] using hLobP)
  exact Tree.eval_iff_ap.2 (gbe14OwnSound L)

/-- Own FairBot self-cooperation, again without reflection in the Löb hypothesis. -/
theorem gbe14OwnFB_self_of (k : Nat) (hk : gbe14OwnBig k) :
    Tree.Eval (gbe14OwnF k) (gbe14OwnF k) Tree.tt := by
  have hraw : 1000000*((gbe14OPP k k (4*k)).size+(gbe14OwnF k).size+gpwB k)
      +1000000*(gbe14OwnSearchT.size+gbe14OwnK+1)+1000000000 ≤ k := by
    simpa only [gbe14OwnBig,gbe14OPPB] using hk
  obtain ⟨hpos,hguardP,hguardF,hnecP,hnecF,hLobP,hLobF,hMut⟩ := gbe14OwnNatBudget hraw
  have h := gbe14OwnF_defC k (gbe14OwnF k)
  have he : (gpwEv (gbe14OwnF k) (gbe14OwnF k) Tree.tt).size = 2*(gbe14OwnF k).size+7 := by
    simpa only [Nat.two_mul] using gbe14OwnEv_tt_size (gbe14OwnF k) (gbe14OwnF k)
  have L := gbe14OwnLob h (by
    simpa only [he,gbe14OwnK] using hLobF)
  exact Tree.eval_iff_ap.2 (gbe14OwnSound L)

/-- Own FairBot cooperates with CB once one checked constant run fits. -/
theorem gbe14OwnFB_CB_of (k : Nat) (hk : (gbe14OwnF k).size+13 ≤ k) :
    Tree.Eval (gbe14OwnF k) gfbCB Tree.tt := by
  apply (gbe14OwnF_coop_iff _ _).2
  have h := gbe14OwnRun (Tree.EvalC.k Tree.tt (gbe14OwnF k))
  exact gbe14OwnPrv_mono (by simp only [Tree.size,Tree.tt]; omega) h

/-- Own PrudentBot and FairBot cooperate by actual graded modal certificates. -/
theorem gbe14OwnMutual_of (k : Nat) (hk : gbe14OwnBig k) :
    Tree.Eval (gbe14OPPB k) (gbe14OwnF k) Tree.tt ∧
      Tree.Eval (gbe14OwnF k) (gbe14OPPB k) Tree.tt := by
  have hraw : 1000000*((gbe14OPP k k (4*k)).size+(gbe14OwnF k).size+gpwB k)
      +1000000*(gbe14OwnSearchT.size+gbe14OwnK+1)+1000000000 ≤ k := by
    simpa only [gbe14OwnBig,gbe14OPPB] using hk
  obtain ⟨hpos,hguardP,hguardF,hnecP,hnecF,hLobP,hLobF,hMut⟩ := gbe14OwnNatBudget hraw
  have h4 := gbe14OwnB_quad hpos
  have c := gbe14OwnConDB (gbe14OwnF k) (gbe14OwnF_defD k gfbDB)
    (j := k) (K := 4*k) hguardF
  have c' : gbe14OwnPrv gbe14OwnSearchT
      (12000*(gbe14OwnF k).size+2000*gpwB k+2000*gbe14OwnSearchT.size+4000000)
      (gpwImp (gbe14OwnCon gbe14OwnSearchT (4*k)) (gpwEv (gbe14OwnF k) gfbDB Tree.ff)) :=
    gbe14OwnPrv_mono (gbe14OwnNatConCost h4 (show gfbDB.size ≤ 10 by decide +kernel)) c
  let mA := 40000*(gbe14OPP k k (4*k)).size+40000*(gbe14OwnF k).size
    +4000*gpwB k+4000*gbe14OwnSearchT.size+8000000
  have hA' : gbe14OwnPrv gbe14OwnSearchT mA
      (gpwImp (gbe14OwnBox gbe14OwnSearchT k (gpwEv (gbe14OwnF k) (gbe14OPP k k (4*k)) Tree.tt))
        (gpwEv (gbe14OPP k k (4*k)) (gbe14OwnF k) Tree.tt)) :=
    gbe14OwnClause_elim k (4*k) h4 hnecF (gbe14OPP_defC k k (4*k) (gbe14OwnF k)) c'
  have hB := gbe14OwnF_defC k (gbe14OPP k k (4*k))
  have he1 := gbe14OwnEv_tt_size (gbe14OPP k k (4*k)) (gbe14OwnF k)
  have he2 : (gpwEv (gbe14OwnF k) (gbe14OPP k k (4*k)) Tree.tt).size =
      (gbe14OPP k k (4*k)).size+(gbe14OwnF k).size+7 := by
    simpa only [Nat.add_comm] using gbe14OwnEv_tt_size (gbe14OwnF k) (gbe14OPP k k (4*k))
  have hR := gbe14OwnRobust hA' hB (by
    simpa only [mA,he1,he2,gbe14OwnK] using hMut)
  obtain ⟨⟨_,hp⟩,⟨_,hf⟩⟩ := hR
  exact ⟨Tree.eval_iff_ap.2 (gbe14OwnSound hp),Tree.eval_iff_ap.2 (gbe14OwnSound hf)⟩

def gbe14OwnFc : Nat := (gbe14OwnF 0).size-2*(gpwN 0).size

theorem gbe14OwnF_size (k : Nat) : (gbe14OwnF k).size = gbe14OwnFc+2*(gpwN k).size := by
  unfold gbe14OwnFc
  simp only [gbe14OwnF,gfbFOf,gfbComp,gfbQ,gfbSelf,gfbV,gfbBF,gfbEvE,gfbSelfE,gfbStemE,
    gpvMkF,Tree.Expr.abs,Tree.Expr.lam,Tree.size,Tree.tt]
  omega

def gbe14OwnThr : Nat :=
  2*(1000000*(gbe14OPc+gbe14OwnFc+12)
    +1000000*(gbe14OwnSearchT.size+gbe14OwnK+1)+1000000000)+gfbSqOf 11000000

/-- Threshold positivity without reducing a closed literal-code size. -/
theorem gbe14OwnNatPositive {k pc fc s c : Nat}
    (h : 2*(1000000*(pc+fc+12)+1000000*(s+c+1)+1000000000) ≤ k) : 1 ≤ k := by
  omega

/-- Combining logarithmic numeral bounds and constant budget terms. -/
theorem gbe14OwnNatThreshold {k p f b b4 s c pc fc n n4 : Nat}
    (h1 : 2*(1000000*(pc+fc+12)+1000000*(s+c+1)+1000000000) ≤ k)
    (h2 : 2*11000000*b ≤ k) (h4 : b4=b+4)
    (hP : p=pc+2*n+3*n+3*n4) (hF : f=fc+2*n)
    (hN : n ≤ b) (hN4 : n4 ≤ b4) :
    1000000*(p+f+b)+1000000*(s+c+1)+1000000000 ≤ k := by
  have hp : p ≤ pc+8*b+12 := by omega
  have hf : f ≤ fc+2*b := by omega
  have hhalf := gfbHalf h1 (show 2*(11000000*b) ≤ k by
    simpa only [Nat.mul_assoc] using h2)
  refine Nat.le_trans ?_ hhalf
  clear h1 h2 h4 hP hF hN hN4 hhalf
  omega

/-- The threshold is explicit and has a nonempty upward-closed budget domain. -/
theorem gbe14OwnBig_of (k : Nat) (hk : gbe14OwnThr ≤ k) : gbe14OwnBig k := by
  have h1 : 2*(1000000*(gbe14OPc+gbe14OwnFc+12)
      +1000000*(gbe14OwnSearchT.size+gbe14OwnK+1)+1000000000) ≤ k :=
    Nat.le_trans (Nat.le_add_right _ _) hk
  have h2 : 2*11000000*gpwB k ≤ k :=
    gfbLogThr (Nat.le_trans (Nat.le_add_left _ _) hk)
  have hpos := gbe14OwnNatPositive h1
  have h4 := gbe14OwnB_quad hpos
  have hP := gbe14OPP_size k k (4*k)
  have hF := gbe14OwnF_size k
  have hN := gpwN_size k
  have hN4 := gpwN_size (4*k)
  unfold gbe14OwnBig gbe14OPPB
  exact gbe14OwnNatThreshold h1 h2 h4 hP hF hN hN4

/-- **All sixteen actual own-search bot cells**, for every `k ≥ gbe14OwnThr`. -/
theorem gbe14OwnTable (k : Nat) (hk : gbe14OwnThr ≤ k) :
    (Tree.Eval gfbDB gfbDB Tree.ff ∧ Tree.Eval gfbDB gfbCB Tree.ff ∧
      Tree.Eval gfbDB (gbe14OwnF k) Tree.ff ∧ Tree.Eval gfbDB (gbe14OPPB k) Tree.ff) ∧
    (Tree.Eval gfbCB gfbDB Tree.tt ∧ Tree.Eval gfbCB gfbCB Tree.tt ∧
      Tree.Eval gfbCB (gbe14OwnF k) Tree.tt ∧ Tree.Eval gfbCB (gbe14OPPB k) Tree.tt) ∧
    (Tree.Eval (gbe14OwnF k) gfbDB Tree.ff ∧ Tree.Eval (gbe14OwnF k) gfbCB Tree.tt ∧
      Tree.Eval (gbe14OwnF k) (gbe14OwnF k) Tree.tt ∧ Tree.Eval (gbe14OwnF k) (gbe14OPPB k) Tree.tt) ∧
    (Tree.Eval (gbe14OPPB k) gfbDB Tree.ff ∧ Tree.Eval (gbe14OPPB k) gfbCB Tree.ff ∧
      Tree.Eval (gbe14OPPB k) (gbe14OwnF k) Tree.tt ∧ Tree.Eval (gbe14OPPB k) (gbe14OPPB k) Tree.tt) := by
  have hb := gbe14OwnBig_of k hk
  have hM := gbe14OwnMutual_of k hb
  have hc : (gbe14OwnF k).size+13 ≤ k := by unfold gbe14OwnBig at hb; omega
  exact ⟨⟨Tree.Eval.k _ _,Tree.Eval.k _ _,Tree.Eval.k _ _,Tree.Eval.k _ _⟩,
    ⟨Tree.Eval.k _ _,Tree.Eval.k _ _,Tree.Eval.k _ _,Tree.Eval.k _ _⟩,
    ⟨gbe14OwnF_DB k,gbe14OwnFB_CB_of k hc,gbe14OwnFB_self_of k hb,hM.2⟩,
    ⟨gbe14OPP_DB k k (4*k),gbe14OPP_CB k k (4*k),hM.1,gbe14OwnPB_self_of k hb⟩⟩
/-- One inhabited full-system end-to-end cooperation/defection example. -/
theorem gbe14OwnAtThreshold :
    Tree.Eval (gbe14OPPB gbe14OwnThr) (gbe14OwnF gbe14OwnThr) Tree.tt ∧
    Tree.Eval (gbe14OwnF gbe14OwnThr) (gbe14OPPB gbe14OwnThr) Tree.tt ∧
    Tree.Eval (gbe14OPPB gbe14OwnThr) gfbCB Tree.ff := by
  have h := gbe14OwnMutual_of gbe14OwnThr (gbe14OwnBig_of _ (Nat.le_refl _))
  exact ⟨h.1,h.2,gbe14OPP_CB _ _ _⟩


end Gat
end TreeCalculus

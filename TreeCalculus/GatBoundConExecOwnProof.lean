/-
# Cheap own-system evaluation clauses

The helpers lift the inherited K/S and S-step rules into own certificates.
**`gbe14OwnF_defD`** proves the actual own FairBot's defection clause using
its checked own R3 constructor and the literal adapter code. No search run
or reflection proof is inserted into the clause. **`gbe14OwnPTmpl_checked`**
derives a boxed-hypothesis template from the supplied literal implication
certificate by checked own necessitation and distribution.

Not proved here. Own PrudentBot interaction and the sixteen-cell table are
separate clients of these checked implication/evaluation operations.
-/
import TreeCalculus.GatBoundConExecOwnSys

namespace TreeCalculus
namespace Gat

theorem gbe14OwnWeak {S X : Tree} {a : Nat} (H : Tree) (h : gbe14OwnPrv S a X) :
    gbe14OwnPrv S (a+X.size+H.size+8) (gpwImp H X) := by
  exact gbe14OwnPrv_mono (by omega)
    (gbe14OwnPrv_mp (gbe14OwnInclude (gbsInclude (gpwPrv_K gpbAx X H))) h)

theorem gbe14OwnCMP {S H A R : Tree} {a b : Nat}
    (h1 : gbe14OwnPrv S a (gpwImp H (gpwImp A R)))
    (h2 : gbe14OwnPrv S b (gpwImp H A)) :
    gbe14OwnPrv S (a+b+H.size+A.size+R.size+15) (gpwImp H R) :=
  by
    have h := gpwSMP (gbe14OwnProp S) h1 h2
    simp only [gbe14OwnProp] at h
    exact gbe14OwnPrv_mono (by omega) h

theorem gbe14OwnSyl {S φ ψ χ : Tree} {a b : Nat}
    (h1 : gbe14OwnPrv S a (gpwImp φ ψ)) (h2 : gbe14OwnPrv S b (gpwImp ψ χ)) :
    gbe14OwnPrv S (a+b+2*φ.size+2*ψ.size+2*χ.size+26) (gpwImp φ χ) :=
  by
    have h := gpwSyl (gbe14OwnProp S) h1 h2
    simp only [gbe14OwnProp] at h
    exact gbe14OwnPrv_mono (by omega) h

theorem gbe14OwnSuf {S X Y : Tree} {a : Nat} (Z : Tree)
    (h : gbe14OwnPrv S a (gpwImp X Y)) :
    gbe14OwnPrv S (a+13*X.size+13*Y.size+13*Z.size+480)
      (gpwImp (gpwImp Y Z) (gpwImp X Z)) :=
  by
    have hp := gpwSuf (gbe14OwnProp S) Z h
    simp only [gbe14OwnProp] at hp
    exact gbe14OwnPrv_mono (by omega) hp

theorem gbe14OwnPerm {S A B C : Tree} {a b : Nat}
    (h1 : gbe14OwnPrv S a (gpwImp A (gpwImp B C))) (h2 : gbe14OwnPrv S b B) :
    gbe14OwnPrv S (a+b+2*A.size+2*B.size+C.size+23) (gpwImp A C) := by
  exact gbe14OwnPrv_mono (by omega) (gbe14OwnCMP h1 (gbe14OwnWeak A h2))

theorem gbe14OwnRunH {S f x v : Tree} {n : Nat} (H : Tree) (h : Tree.EvalC f x v n) :
    gbe14OwnPrv S (n+2*f.size+2*x.size+v.size+H.size+21) (gpwImp H (gpwEv f x v)) :=
  gbe14OwnInclude (gbsInclude (gpbRunH H h))

theorem gbe14OwnSH {S H x y z xz yz r : Tree} {a b c : Nat}
    (h1 : gbe14OwnPrv S a (gpwImp H (gpwEv x z xz)))
    (h2 : gbe14OwnPrv S b (gpwImp H (gpwEv y z yz)))
    (h3 : gbe14OwnPrv S c (gpwImp H (gpwEv xz yz r))) :
    gbe14OwnPrv S (a+b+c+4*H.size+12*(x.size+y.size+z.size+xz.size+yz.size+r.size)+41000)
      (gpwImp H (gpwEv (.fork (.stem x) y) z r)) := by
  have w := gbe14OwnWeak H (gbe14OwnInclude (S := S) (gbsInclude (gpbAx_R2 x y z xz yz r)))
  have c1 := gbe14OwnCMP w h1
  have c2 := gbe14OwnCMP c1 h2
  have c3 := gbe14OwnCMP c2 h3
  refine gbe14OwnPrv_mono ?_ c3
  simp only [gfbR2,gpwImp,gpwEv,Tree.size]
  omega

theorem gbe14OwnSH2 {S H1 H2 x y z xz yz r : Tree} {a b c : Nat}
    (h1 : gbe14OwnPrv S a (gpwImp H1 (gpwEv x z xz)))
    (h2 : gbe14OwnPrv S b (gpwEv y z yz))
    (h3 : gbe14OwnPrv S c (gpwImp H2 (gpwEv xz yz r))) :
    gbe14OwnPrv S (a+b+c+30*(H1.size+H2.size)
      +60*(x.size+y.size+z.size+xz.size+yz.size+r.size)+42000)
      (gpwImp H1 (gpwImp H2 (gpwEv (.fork (.stem x) y) z r))) := by
  have w := gbe14OwnWeak H1 (gbe14OwnInclude (S := S) (gbsInclude (gpbAx_R2 x y z xz yz r)))
  have c1 := gbe14OwnCMP w h1
  have c2 := gbe14OwnCMP c1 (gbe14OwnWeak H1 h2)
  have s := gbe14OwnSuf (gpwEv (.fork (.stem x) y) z r) h3
  have t := gbe14OwnSyl c2 s
  refine gbe14OwnPrv_mono ?_ t
  simp only [gfbR2,gpwImp,gpwEv,Tree.size]
  omega

/-- Checked R3 at its actual certificate cost. -/
theorem gbe14OwnR3_prv (S kN φ : Tree) :
    gbe14OwnPrv S (kN.size+φ.size+10)
      (gpwImp (gpwImp (gbe14OwnQ S kN φ) .leaf) (gpwEv S (.fork kN φ) Tree.ff)) := by
  let pl := Tree.fork kN φ
  have hc : gbe14OwnR3C S (gbe14OwnR3P pl) pl = some
      (gpwImp (gpwImp (gbe14OwnQ S kN φ) .leaf) (gpwEv S (.fork kN φ) Tree.ff),
        (gbe14OwnR3P pl).size) := rfl
  refine ⟨_,_,.r3 hc,?_⟩
  simp only [pl,gbe14OwnR3P,Tree.size,gpwNum_size]
  omega

/-- The negative adapter clause follows from checked own R3 and code composition. -/
theorem gbe14OwnBot_R3 (k : Nat) (φ : Tree) :
    gbe14OwnPrv gbe14OwnSearchT (500*(gbe14OwnSearchT.size+(gpwN k).size+φ.size)+100000)
      (gpwImp (gpwImp (gbe14OwnBox gbe14OwnSearchT k φ) .leaf)
        (gpwEv gbe14OwnBotSearchT (gfbQuery .leaf k φ) Tree.ff)) := by
  let H := gpwImp (gbe14OwnBox gbe14OwnSearchT k φ) .leaf
  let q := gfbQuery .leaf k φ
  have h1 := gbe14OwnRunH (S := gbe14OwnSearchT) H (Tree.EvalC.k gbe14OwnSearchT q)
  have h2 := gbe14OwnRunH (S := gbe14OwnSearchT) H (gfbSnd_run q)
  have h3 := gbe14OwnR3_prv gbe14OwnSearchT (gpwN k) φ
  have h := gbe14OwnSH h1 h2 h3
  have hP : Tree.sndT.size ≤ 100 := by decide +kernel
  refine gbe14OwnPrv_mono ?_ h
  simp only [H,q,gbe14OwnBox,gbe14OwnQ,gfbQuery,gfbSndC,gfbSnd,gpwEv,gpwImp,Tree.size,Tree.tt,Tree.ff]
  omega

/-- **A cheap checked own FairBot defection clause.** -/
theorem gbe14OwnF_defD (k : Nat) (Y : Tree) :
    gbe14OwnPrv gbe14OwnSearchT (10000*(gbe14OwnF k).size+10000*Y.size+1000000)
      (gpwImp (gpwImp (gbe14OwnBox gbe14OwnSearchT k (gpwEv Y (gbe14OwnF k) Tree.tt)) .leaf)
        (gpwEv (gbe14OwnF k) Y Tree.ff)) := by
  let H := gpwImp (gbe14OwnBox gbe14OwnSearchT k (gpwEv Y (gbe14OwnF k) Tree.tt)) .leaf
  have h1 := gbe14OwnRunH (S := gbe14OwnSearchT) H (Tree.EvalC.k gbe14OwnBotSearchT Y)
  have h2 := gbe14OwnRunH (S := gbe14OwnSearchT) H (gfbQ_run gbe14OwnBotSearchT .leaf k Y)
  have h3 := gbe14OwnBot_R3 k (gpwEv Y (gbe14OwnF k) Tree.tt)
  have h := gbe14OwnSH h1 h2 h3
  have hF := gfbFOf_size gbe14OwnBotSearchT .leaf k
  have hQ := gfbQ_size_ge gbe14OwnBotSearchT .leaf k
  have hN := gfbNQ_le gbe14OwnBotSearchT .leaf k
  have hS : gbe14OwnSearchT.size ≤ gbe14OwnBotSearchT.size := by
    simp only [gbe14OwnBotSearchT,gfbComp,Tree.size]
    omega
  refine gbe14OwnPrv_mono ?_ h
  simp only [H,gbe14OwnBox,gbe14OwnQ,gpwEv,gpwImp,gfbQuery,Tree.size,Tree.tt,Tree.ff]
  change (gbe14OwnF k).size = _ at hF
  have hEq : (gfbFOf gbe14OwnBotSearchT .leaf k).size = (gbe14OwnF k).size := rfl
  omega
/-- A dedicated derived own-template certificate: necessitate the supplied
implication proof, then apply checked own distribution to the boxed hypothesis. -/
def gbe14OwnPTmpl (a b c φ ψ p : Tree) : Tree :=
  gbsPMP (gbe14OwnLaw (.fork (.stem .leaf) (.fork a (.fork b (.fork c (.fork φ ψ))))))
    (gbe14OwnNec a p)

/-- The own-template constructor preserves literal certificates and checks its grades. -/
theorem gbe14OwnPTmpl_checked {S a b c φ ψ p : Tree} {m : Nat}
    (hp : gbe14OwnR S p (gpwImp φ ψ) m) (hm : m ≤ gpwVal a)
    (hg : gpwVal a+gpwVal b+5 ≤ gpwVal c) :
    gbe14OwnR S (gbe14OwnPTmpl a b c φ ψ p)
      (gpwImp (gbe14OwnQ S b φ) (gbe14OwnQ S c ψ))
      (gbe14OwnPTmpl a b c φ ψ p).size := by
  let pl := Tree.fork (.stem .leaf) (.fork a (.fork b (.fork c (.fork φ ψ))))
  have hl : gbe14OwnLawC S (gbe14OwnLaw pl) pl = some
      (gpwImp (gbe14OwnQ S a (gpwImp φ ψ))
        (gpwImp (gbe14OwnQ S b φ) (gbe14OwnQ S c ψ)),(gbe14OwnLaw pl).size) := by
    simp [pl,gbe14OwnLawC,hg]
  have hr := gbe14OwnR.mp (gbe14OwnR.law hl) (gbe14OwnR.nec hp hm)
  have hs : (gbe14OwnLaw pl).size+(gbe14OwnNec a p).size+5 =
      (gbe14OwnPTmpl a b c φ ψ p).size := by
    simp only [pl,gbe14OwnPTmpl,gbsPMP,Tree.size]
    omega
  rw [hs] at hr
  exact hr

/-- A size formula, separate from every runtime claim, for the stored template proof. -/
theorem gbe14OwnPTmpl_size (a b c φ ψ p : Tree) :
    (gbe14OwnPTmpl a b c φ ψ p).size =
      p.size+2*a.size+b.size+c.size+φ.size+ψ.size+25 := by
  simp only [gbe14OwnPTmpl,gbe14OwnLaw,gbe14OwnNec,gbsPMP,Tree.size,gpwNum_size]
  omega


end Gat
end TreeCalculus

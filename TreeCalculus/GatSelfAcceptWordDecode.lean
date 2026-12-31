/-
# A literal numeric decoder for ordered monoid words

The input of each recursive function is the original term code paired with
a suffix word. This keeps the recursor at the existing type `ℕ → ℕ`.
Multiplication applies the previous decoder first to the right child and
then to the left child. A separate syntax recognizer excludes malformed
terms; the decoder is nevertheless defined on every natural number.

* **`gsa14WordStep_rel`**: the numeric decoding step preserves actual
  primitive relations, including derivable substitution and computation.
* **`gsa14WordDec_typed`**: the literal decoder is an actual typed term of
  `giPres`, with arbitrary open fuel, original syntax code and suffix.

Not proved here. Computation or faithfulness of this literal decoder, or
uniform internal soundness for accepted numeric fragment certificates.
-/
import TreeCalculus.GatSelfAcceptMonSyntaxCode
import TreeCalculus.GatSelfAcceptWord

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- One parsing layer; the code and suffix are the two halves of `u`. -/
def gsa14WordStepA (G : GskAlg) (iteN : G.B → G.N → G.N → G.N)
    (dbl succ : G.N → G.N) (r : G.N → G.N) (u : G.N) : G.N :=
  let t := G.l u
  let z := G.r u
  let op := G.l (G.half t)
  let args := G.r (G.half t)
  iteN (G.odd t)
    (iteN (G.eq op (G.num 1)) z
      (r (G.pair (G.hd args) (r (G.pair (G.hd (G.tl args)) z)))))
    (iteN (G.eq t (G.num 0)) (dbl z) (succ (dbl z)))

/-- Relational preservation of exactly this decoder step. -/
theorem gsa14WordStep_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {ifG : G.B → G.N → G.N → G.N} {ifC : C.B → C.N → C.N → C.N}
    {dblG succG : G.N → G.N} {dblC succC : C.N → C.N}
    {r : G.N → G.N} {fr : X → C.N → C.N} {u : G.N} {fu : X → C.N}
    (hif : ∀ {b fb a fa c fc}, R.RB b fb → R.RN a fa → R.RN c fc →
      R.RN (ifG b a c) (fun x => ifC (fb x) (fa x) (fc x)))
    (hdbl : ∀ {a fa}, R.RN a fa → R.RN (dblG a) (fun x => dblC (fa x)))
    (hsucc : ∀ {a fa}, R.RN a fa → R.RN (succG a) (fun x => succC (fa x)))
    (hr : ∀ {a fa}, R.RN a fa → R.RN (r a) (fun x => fr x (fa x))) (hu : R.RN u fu) :
    R.RN (gsa14WordStepA G ifG dblG succG r u)
      (fun x => gsa14WordStepA C ifC dblC succC (fr x) (fu x)) := by
  simp only [gsa14WordStepA]
  repeat' (first
    | assumption
    | apply hif | apply hdbl | apply hsucc | apply hr
    | apply R.eq | apply R.odd | apply R.l | apply R.r | apply R.half
    | apply R.pair | apply R.hd | apply R.tl | apply R.num)

/-- All-code numeric counterpart, with identity action at zero fuel. -/
noncomputable def gsa14WordDecG : Nat → Nat → Nat
  | 0, u => gskNice.r u
  | n + 1, u => gsa14WordStepA (gskAlgOf gskNice) (fun (b : Bool) (a c : Nat) => cond b a c)
      (fun (z : Nat) => 2 * z) (fun (z : Nat) => z + 1) (gsa14WordDecG n) u

def gsa14WordDecBase (g : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g)) (gskRI (giNE g) (qS g (giNatTy g)))
def gsa14WordDecBody (g : Tm) : Tm :=
  gsa14WordStepA (gskAlgT (gskK g)) (gskIfN (gskK g)) (ginDblI (gskK g)) (giSucc (gskK g))
    (gskApN (gskK g) (gskRv g)) (gskLv g)
def gsa14WordDecStep (g : Tm) : Tm :=
  Examples.TT.lamTm (gskH g) (giNatTy (gskH g)) (giNatTy (gskK g)) (gsa14WordDecBody g)
def gsa14WordDecI (g n t z : Tm) : Tm :=
  gskApN g (giRec g (gskNN (giNE g)) (gsa14WordDecBase g) (gsa14WordDecStep g) n)
    (gskPairI g t z)

theorem gsa14WordDecBase_typed {g : Tm} (hg : GinT g Con) :
    GinT (gsa14WordDecBase g) (TmS g (gskNN g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) (gskT_R (ginT_NE hg) (ginT_qN hg))

theorem gsa14WordDecBody_typed {g : Tm} (hg : GinT g Con) :
    GinT (gsa14WordDecBody g) (TmS (gskK g) (giNatTy (gskK g))) := by
  have hK := gskT_K hg
  exact gsa14WordStep_rel (gskRelT (gskK g) hK)
    (ifC := fun _ a _ => a) (dblC := fun a => a) (succC := fun a => a)
    (fr := fun _ n => n) (fu := fun _ => (gskAlgOf gskNice).num 0)
    (fun hb ha hc => gskT_ifN hK hb ha hc)
    (fun ha => ginT_dbl hK ha) (fun ha => ginT_succ hK ha)
    (fun ha => gskT_apN hK (gskT_Rv hg) ha) (gskT_Lv hg)

theorem gsa14WordDecStep_typed {g : Tm} (hg : GinT g Con) :
    GinT (gsa14WordDecStep g) (TmS (gskH g) (gskNN (gskH g))) :=
  ginT_lam (gskT_H hg) (ginT_nat (gskT_H hg)) (ginT_nat (gskT_K hg)) (gsa14WordDecBody_typed hg)

/-- The actual decoder is typed on arbitrary open numeric inputs. -/
theorem gsa14WordDec_typed {g n t z : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (ht : GinT t (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) :
    GinT (gsa14WordDecI g n t z) (TmS g (giNatTy g)) :=
  gskT_apN hg (ginT_recC gskNN gskT_NN gskNNSub hg (gsa14WordDecBase_typed hg)
    (gsa14WordDecStep_typed hg) hn) (gskT_pair hg ht hz)

end Gat
end TreeCalculus

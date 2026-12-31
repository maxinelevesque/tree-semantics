/-
# Actual internal equality of flattened ordered-word codes

Flattening is the actual original-code decoder at suffix seed one. Its
binary-prefix representation keeps the leading sentinel and hence word
length and order. The internal proof is the actual certificate recursor,
with the actual whole checker and syntax-only grammar as its premise.

* **`gsa14WordFlat_code`**: on every original expression code at sufficient
  syntactic fuel, actual flattening computes its faithful ordered-word code.
* **`gsa14MonoidSoundPf_typed`**: one closed term proves that accepted
  restricted numeric equations have equal internally flattened word codes.

Not proved here. Soundness for unrestricted checker inputs or arbitrary
presentations. Seed-one faithfulness and arbitrary numeric code-image
inversion are proved separately; neither is assumed as a guard here.
-/
import TreeCalculus.GatSelfAcceptFragAccepted
import TreeCalculus.GatSelfAcceptWordDecodeCode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14WordFlatI (g m t : Tm) : Tm := gsa14WordDecI g m t (giNum g 1)

theorem gsa14WordFlat_code {g : Tm} (hg : GinT g Con) (a : gsa14MonT) (m : Nat)
    (hm : gsa14MonTHt a < m) :
    GinE (gsa14WordFlatI g (giNum g m) (giNum g (ginCodeTm (gsa14MonTerm a))))
      (giNum g (gsa14WordCode (gsa14MonWord a))) (TmS g (giNatTy g)) := by
  have e := gsa14WordDec_code hg a m 1 hm
  rw [gsa14WordAct_seed] at e
  exact e

def gsa14MonoidSoundF (g n m x : Tm) : Tm := gsa14FragAcceptedF g n m x (giNum g 1)

def gsa14MonoidSoundBody :
    gsa14NatImp (gseG3 Examples.TT.emp)
      (gskAnd (gskAlgT (gseG3 Examples.TT.emp))
        (gskApB (gseG3 Examples.TT.emp)
          (gskChkI (gseG3 Examples.TT.emp) (gseV3a Examples.TT.emp)
            (giNum (gseG3 Examples.TT.emp) (gskCodePres Examples.Mon.pres))) (gseV3c Examples.TT.emp))
        (gsa14FragValidI (gseG3 Examples.TT.emp) (gseV3a Examples.TT.emp) (gseV3b Examples.TT.emp) (gseV3c Examples.TT.emp)))
      (gsa14WordFlatI (gseG3 Examples.TT.emp) (gseV3b Examples.TT.emp)
        (gsa14FragEqLeft (gskAlgT (gseG3 Examples.TT.emp)) (gseV3c Examples.TT.emp)))
      (gsa14WordFlatI (gseG3 Examples.TT.emp) (gseV3b Examples.TT.emp)
        (gsa14FragEqRight (gskAlgT (gseG3 Examples.TT.emp)) (gseV3c Examples.TT.emp))) :=
  let h0 := ginT_emp
  let h1 := ginT_NE h0
  let h2 := ginT_NE h1
  let h3 := ginT_NE h2
  let hn := gseT_WN h2 (gseT_WN h1 (ginT_qN h0))
  let hm := gseT_WN h2 (ginT_qN h1)
  let hx := ginT_qN h2
  gsa14FragAcceptedCore (g := gseG3 Examples.TT.emp) (n := gseV3a Examples.TT.emp)
    (m := gseV3b Examples.TT.emp) (x := gseV3c Examples.TT.emp) (z := giNum (gseG3 Examples.TT.emp) 1)
    h3 hn hm hx (ginT_num h3 1)

def gsa14MonoidSoundPf : Tm :=
  gseLam3 gsa14MonoidSoundF (fun _ _ _ _ => gsa14MonoidSoundBody.term) Examples.TT.emp

def gsa14MonoidSoundTy : Tm := gseAll3 gsa14MonoidSoundF Examples.TT.emp

theorem gsa14MonoidSoundPf_typed : GinT gsa14MonoidSoundPf (TmS Examples.TT.emp gsa14MonoidSoundTy) := by
  have h0 := ginT_emp
  have h1 := ginT_NE h0
  have h2 := ginT_NE h1
  have h3 := ginT_NE h2
  have hF := gsa14NatImpF_typed h3 gsa14MonoidSoundBody.guard
    gsa14MonoidSoundBody.left gsa14MonoidSoundBody.right
  exact ginT_lam h0 (ginT_nat h0) (ginT_pi h1 (ginT_nat h1) (ginT_pi h2 (ginT_nat h2) hF))
    (ginT_lam h1 (ginT_nat h1) (ginT_pi h2 (ginT_nat h2) hF)
      (ginT_lam h2 (ginT_nat h2) hF gsa14MonoidSoundBody.typed))

end Gat
end TreeCalculus

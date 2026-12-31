/-
# Actual internal rejection of commutativity in the two-generator fragment

The ordered words `xy` and `yx` flatten at seed one to the different
numerals six and five. Applying the actual internal certificate soundness
recursor would give their natural-number identity. Actual equality testing
and Boolean identity symmetry turn that into truth of false.

* **`gsa14MonoidNoncommPf_typed`**: one closed term proves that no arbitrary
  numeric certificate at any proof fuel can satisfy the restricted original
  grammar for `xy = yx` at syntax budget two.

Not proved here. Rejection of commutativity by the unrestricted checker or
by arbitrary monoid presentations. No set-model consistency argument is
used; this is an actual internal proof function to `Id Bool false true`.
-/
import TreeCalculus.GatSelfAcceptMonoidSound
import TreeCalculus.GatSelfAcceptFragIH

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14MonXYCode : Nat := ginCodeTm (gsa14MonTerm (.mul .x .y))
def gsa14MonYXCode : Nat := ginCodeTm (gsa14MonTerm (.mul .y .x))

def gsa14MonoidNoncommGuard (g n d : Tm) : Tm :=
  gsa14FragValidI g n (giNum g 2)
    (gsa14FragProblem (gskAlgT g) (giNum g gsa14MonXYCode) (giNum g gsa14MonYXCode) d)

def gsa14MonoidNoncommF (g n d : Tm) : Tm :=
  gsa14MonoF g (gsa14MonoidNoncommGuard g n d) (ginFf g)

def gsa14MonoidNoncommCore {g n d : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14MonoWitness g (gsa14MonoidNoncommGuard g n d) (ginFf g) := by
  have hM := ginT_num hg 2
  have hA := ginT_num hg gsa14MonXYCode
  have hB := ginT_num hg gsa14MonYXCode
  have hZ := ginT_num hg 1
  let w := gsa14FragIHProblem hg hn hM hA hB hd hZ (gsa14FragSoundInd_typed hg hn)
  have eA : GinE (gsa14WordFlatI g (giNum g 2) (giNum g gsa14MonXYCode)) (giNum g 6) (TmS g (giNatTy g)) :=
    gsa14WordFlat_code hg (.mul .x .y) 2 (by decide)
  have eB : GinE (gsa14WordFlatI g (giNum g 2) (giNum g gsa14MonYXCode)) (giNum g 5) (TmS g (giNatTy g)) :=
    gsa14WordFlat_code hg (.mul .y .x) 2 (by decide)
  let wN := gsa14NatImpConvert hg w w.guard (ginT_num hg 6) (ginT_num hg 5) (.refl w.guard) eA eB
  have hP := gsa14Truth_typed hg wN.guard
  have hE := ginT_ext hg hP
  have hp := ginT_p hg hP
  have hInput := ginConv hE (ginT_q hg hP) (gsa14Truth_sub hE hg hp wN.guard)
  let eRaw := gsa14NatImpApply hE (gsa14NatImpSub hE hg hp wN) hInput
  let eNum := gsa14NatEqConvert hE eRaw (ginT_num hE 6) (ginT_num hE 5)
    (ginNumSub hE hg hp 6) (ginNumSub hE hg hp 5)
  let eTest := gsa14NatEqTest hE eNum 6
  let eTF := gsa14BoolEqConvert hE eTest (ginT_true hE) (ginT_false hE)
    (gsa14EqNum hE 6 6) (gsa14EqNum hE 5 6)
  let eFalse := gsa14BoolEqSymm hE eTF
  have eF := (gsa14Truth_sub hE hg hp (ginT_false hg)).trans
    (gsa14Truth_cong hE (gslS_falseSub hE hg hp))
  exact ⟨wN.guard, ginT_false hg,
    gseLamA g (gsa14Truth g (gsa14MonoidNoncommGuard g n d)) (gsa14Truth g (ginFf g)) eFalse.term,
    gseT_lamA hg hP (gsa14Truth_typed hg (ginT_false hg)) (ginConv hE eFalse.typed eF.symm)⟩

def gsa14MonoidNoncommBody : gsa14MonoWitness giG2 (gsa14MonoidNoncommGuard giG2 giVa giVb) (ginFf giG2) :=
  gsa14MonoidNoncommCore ginT_G2 ginT_Va ginT_Vb

def gsa14MonoidNoncommPf : Tm :=
  gsiLam2 gsa14MonoidNoncommF (fun _ _ _ => gsa14MonoidNoncommBody.term) Examples.TT.emp

def gsa14MonoidNoncommTy : Tm := gseAll2 gsa14MonoidNoncommF Examples.TT.emp

theorem gsa14MonoidNoncommPf_typed :
    GinT gsa14MonoidNoncommPf (TmS Examples.TT.emp gsa14MonoidNoncommTy) := by
  have hF := gsa14MonoF_typed ginT_G2 gsa14MonoidNoncommBody.left gsa14MonoidNoncommBody.right
  exact ginT_lam ginT_emp (ginT_nat ginT_emp) (ginT_pi ginT_G1 (ginT_nat ginT_G1) hF)
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) hF gsa14MonoidNoncommBody.typed)

end Gat
end TreeCalculus

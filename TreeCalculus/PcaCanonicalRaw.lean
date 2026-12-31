/-
# Raw K1 zero-test and predecessor indices

**pcn14RawZero_spec** produces the actual chosen source Booleans k and ffE,
rather than aliases 0 and 1. **pcn14RawPred_spec** realizes raw natural
predecessor. The programs are obtained from existing PRec universality.

Not proved here. Raw K1 numbers are not its internal Curry numerals.
Transport of these programs through an arbitrary morphism occurs separately.
-/
import TreeCalculus.PcaCanonicalDecidable
import TreeCalculus.PcaCanonicalForward

namespace TreeCalculus

noncomputable def pcn14RawZeroP : PRec :=
  .prec (Tree.constP pk1K1.k) (Tree.constP pk1K1.ffE)

theorem pcn14RawZeroP_spec : ∀ n,
    pcn14RawZeroP.Ev [n] (if n = 0 then pk1K1.k else pk1K1.ffE)
  | 0 => .precZero (Tree.constP_ev _ _)
  | n + 1 => .precSucc (pcn14RawZeroP_spec n) (Tree.constP_ev _ _)

noncomputable def pcn14RawZero : Nat :=
  Classical.choose (Tree.knat_universal pcn14RawZeroP)

theorem pcn14RawZero_spec (n : Nat) :
    pk1K1.app pcn14RawZero n (if n = 0 then pk1K1.k else pk1K1.ffE) :=
  Classical.choose_spec (Tree.knat_universal pcn14RawZeroP) n _ (pcn14RawZeroP_spec n)

noncomputable def pcn14RawPred : Nat :=
  Classical.choose (Tree.knat_universal PRec.predP)

theorem pcn14RawPred_spec (n : Nat) :
    pk1K1.app pcn14RawPred n (n - 1) :=
  Classical.choose_spec (Tree.knat_universal PRec.predP) n _ (PRec.predP_ev n)

end TreeCalculus

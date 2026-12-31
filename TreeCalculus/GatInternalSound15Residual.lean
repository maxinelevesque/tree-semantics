/-
# The literal remaining uniform internal sentence

The sentence below quantifies INSIDE giPres over fuel and arbitrary numeric
derivation codes for the well-typed false equation in the two-point example.
Only its type formation is proved. GatInternalSound15Examples instead
constructs a proof for every actual Deriv at each adequate numeral fuel.
Keeping the missing sentence explicit prevents confusing that computable
schema with one uniform internal induction term.

Not proved here. An inhabitant of r15SoundUniformFalseTy. In particular
there is no theorem asserting r15SoundUniformFalseTy is inhabited and no
structure field or caller-supplied conclusion replacing that obligation.
-/
import TreeCalculus.GatInternalSound15Examples

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The original judgement code paired with a genuinely arbitrary numeric
derivation code. This is not the monoid-specific restricted problem codec. -/
def r15SoundFalseProblem (g d : Tm) : Tm :=
  gskPairI g (giNum g (gskCodeJ r15SoundFalseJ)) d

def r15SoundUniformFalseF (g n d : Tm) : Tm :=
  gsa14MonoF g
    (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP))) (r15SoundFalseProblem g d))
    (ginFf g)

def r15SoundUniformFalseTy : Tm := gseAll2 r15SoundUniformFalseF Examples.TT.emp

theorem r15SoundUniformFalseF_typed {g n d : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    GinT (r15SoundUniformFalseF g n d) (Ty g) :=
  gsa14MonoF_typed hg
    (gskT_apB hg (gskT_chk hg hn (ginT_num hg (gskCodePres r15SoundExampleP)))
      (gskT_pair hg (ginT_num hg (gskCodeJ r15SoundFalseJ)) hd)) (ginT_false hg)

theorem r15SoundUniformFalseTy_typed : GinT r15SoundUniformFalseTy (Ty Examples.TT.emp) :=
  ginT_pi ginT_emp (ginT_nat ginT_emp)
    (ginT_pi ginT_G1 (ginT_nat ginT_G1) (r15SoundUniformFalseF_typed ginT_G2 ginT_Va ginT_Vb))

end Gat
end TreeCalculus

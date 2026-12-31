/-
# Closed internal soundness sentences uniform in represented models

Two actual object binders quantify over a model program and an assignment
program, both Nat -> Nat. The model receives the original operation index
paired with its evaluated fixed-arity argument tuple. For each actual
finite ground presentation and actual candidate Deriv, one closed giPres
term proves that its finite axiom-validity guard and literal whole-checker
acceptance imply identity of the interpreted endpoints. Acceptance is not
a host premise of this theorem. All operations and equality laws are
represented by actual object terms and J-based proof constructors.

Not proved here. Internal quantification over presentation/derivation
codes, or an interpreter for arbitrary giPres term codes. Model programs
are actual function parameters, not claims that arbitrary encoded total
functions can be internally evaluated. Proof-fuel adequacy remains the
external syntactic bound on each actual candidate's height.
-/
import TreeCalculus.GatInternalSound15Instances

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- An operation's actual model program takes its original symbol index
and fixed-arity tuple. No operation law is postulated in this definition. -/
def r15SoundProgramOp (g F : Tm) (f : Nat) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g))
    (gskApN (giNE g) (gsa14NSub (giNE g) g (pS g (giNatTy g)) F)
      (gskPairI (giNE g) (giNum (giNE g) f) (qS g (giNatTy g))))

theorem r15SoundProgramOp_typed {g F : Tm} (hg : GinT g Con)
    (hF : GinT F (TmS g (gskNN g))) (f : Nat) :
    GinT (r15SoundProgramOp g F f) (TmS g (gskNN g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_nat (ginT_NE hg))
    (gskT_apN (ginT_NE hg) (gsa14NSubT (ginT_NE hg) hg (ginT_p hg (ginT_nat hg)) hF)
      (gskT_pair (ginT_NE hg) (ginT_num (ginT_NE hg) f) (ginT_qN hg)))

def r15SoundProgramEnv (g E : Tm) (i : Nat) : Tm := gskApN g E (giNum g i)

def r15SoundModelsG1 : Tm := ext Examples.TT.emp (gskNN Examples.TT.emp)
def r15SoundModelsG2 : Tm := ext r15SoundModelsG1 (gskNN r15SoundModelsG1)

def r15SoundModelVariable : Tm :=
  gsa14NSub r15SoundModelsG2 r15SoundModelsG1 (pS r15SoundModelsG1 (gskNN r15SoundModelsG1))
    (qS Examples.TT.emp (gskNN Examples.TT.emp))

def r15SoundEnvVariable : Tm := qS r15SoundModelsG1 (gskNN r15SoundModelsG1)

theorem r15SoundModelsG1_typed : GinT r15SoundModelsG1 Con := ginT_ext ginT_emp (gskT_NN ginT_emp)
theorem r15SoundModelsG2_typed : GinT r15SoundModelsG2 Con :=
  ginT_ext r15SoundModelsG1_typed (gskT_NN r15SoundModelsG1_typed)

theorem r15SoundModelVariable_typed : GinT r15SoundModelVariable (TmS r15SoundModelsG2 (gskNN r15SoundModelsG2)) := by
  have h1 := r15SoundModelsG1_typed
  have hA := gskT_NN ginT_emp
  have hp1 := ginT_p ginT_emp hA
  have hq1 := ginConv h1 (ginT_q ginT_emp hA) (gskNNSub h1 ginT_emp hp1)
  exact gsa14NSubT r15SoundModelsG2_typed h1 (ginT_p h1 (gskT_NN h1)) hq1

theorem r15SoundEnvVariable_typed : GinT r15SoundEnvVariable (TmS r15SoundModelsG2 (gskNN r15SoundModelsG2)) := by
  have h1 := r15SoundModelsG1_typed
  exact ginConv r15SoundModelsG2_typed (ginT_q h1 (gskT_NN h1))
    (gskNNSub r15SoundModelsG2_typed h1 (ginT_p h1 (gskT_NN h1)))

def r15SoundAllModelsF (P : Pres) (Γ : Ctx) (t u : Tm) (A : Srt) (d : Deriv) (n : Nat) : Tm :=
  gsa14NatImpF r15SoundModelsG2
    (r15SoundGuard r15SoundModelsG2 (r15SoundProgramOp r15SoundModelsG2 r15SoundModelVariable)
      (r15SoundProgramEnv r15SoundModelsG2 r15SoundEnvVariable) P (.tmEq Γ t u A) d n)
    (r15SoundEval r15SoundModelsG2 (r15SoundProgramOp r15SoundModelsG2 r15SoundModelVariable)
      (r15SoundProgramEnv r15SoundModelsG2 r15SoundEnvVariable) t)
    (r15SoundEval r15SoundModelsG2 (r15SoundProgramOp r15SoundModelsG2 r15SoundModelVariable)
      (r15SoundProgramEnv r15SoundModelsG2 r15SoundEnvVariable) u)

def r15SoundAllModelsTy (P : Pres) (Γ : Ctx) (t u : Tm) (A : Srt) (d : Deriv) (n : Nat) : Tm :=
  Examples.TT.piTy Examples.TT.emp (gskNN Examples.TT.emp)
    (Examples.TT.piTy r15SoundModelsG1 (gskNN r15SoundModelsG1) (r15SoundAllModelsF P Γ t u A d n))

def r15SoundAllModelsBody {P : Pres} (hP : r15SoundGround P = true)
    (Γ : Ctx) (t u : Tm) (A : Srt) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    gsa14NatImp r15SoundModelsG2
      (r15SoundGuard r15SoundModelsG2 (r15SoundProgramOp r15SoundModelsG2 r15SoundModelVariable)
        (r15SoundProgramEnv r15SoundModelsG2 r15SoundEnvVariable) P (.tmEq Γ t u A) d n)
      (r15SoundEval r15SoundModelsG2 (r15SoundProgramOp r15SoundModelsG2 r15SoundModelVariable)
        (r15SoundProgramEnv r15SoundModelsG2 r15SoundEnvVariable) t)
      (r15SoundEval r15SoundModelsG2 (r15SoundProgramOp r15SoundModelsG2 r15SoundModelVariable)
        (r15SoundProgramEnv r15SoundModelsG2 r15SoundEnvVariable) u) :=
  r15SoundInternalInstance hP r15SoundModelsG2_typed _ _
    (r15SoundProgramOp_typed r15SoundModelsG2_typed r15SoundModelVariable_typed)
    (fun i => gskT_apN r15SoundModelsG2_typed r15SoundEnvVariable_typed (ginT_num r15SoundModelsG2_typed i))
    Γ t u A d n hn

/-- This is one CLOSED object term uniform in arbitrary actual model and
assignment programs; it is a computable schema in P/J/d/n, not a single
internal induction over their numeric encodings. -/
def r15SoundAllModelsPf {P : Pres} (hP : r15SoundGround P = true)
    (Γ : Ctx) (t u : Tm) (A : Srt) (d : Deriv) (n : Nat) (hn : gskHt d < n) : Tm :=
  Examples.TT.lamTm Examples.TT.emp (gskNN Examples.TT.emp)
    (Examples.TT.piTy r15SoundModelsG1 (gskNN r15SoundModelsG1) (r15SoundAllModelsF P Γ t u A d n))
    (Examples.TT.lamTm r15SoundModelsG1 (gskNN r15SoundModelsG1) (r15SoundAllModelsF P Γ t u A d n)
      (r15SoundAllModelsBody hP Γ t u A d n hn).term)

theorem r15SoundAllModelsPf_typed {P : Pres} (hP : r15SoundGround P = true)
    (Γ : Ctx) (t u : Tm) (A : Srt) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    GinT (r15SoundAllModelsPf hP Γ t u A d n hn)
      (TmS Examples.TT.emp (r15SoundAllModelsTy P Γ t u A d n)) := by
  let w := r15SoundAllModelsBody hP Γ t u A d n hn
  have hB := gsa14NatImpF_typed r15SoundModelsG2_typed w.guard w.left w.right
  have hPi := ginT_pi r15SoundModelsG1_typed (gskT_NN r15SoundModelsG1_typed) hB
  exact ginT_lam ginT_emp (gskT_NN ginT_emp) hPi
    (ginT_lam r15SoundModelsG1_typed (gskT_NN r15SoundModelsG1_typed) hB w.typed)

end Gat
end TreeCalculus

/-
# Compact checked degree-zero doubling calls

**`rpu14Double_check`** accepts every finite doubling-call table.
**`rpu14Double_degree`** proves degree zero for both time and output-size
analysis, and safe coefficient zero. **`rpu14Double_eval`** computes the
independently specified full binary output by the actual compiled entry.
**`rpu14Double_output_size`** and **`rpu14Double_step_coefficient`** give the
exact exponential output and step-coefficient recurrences.

Not proved here. Polynomial source/compiled encoding bounds and the resulting
uniform coefficient obstruction are subsequent clients; this family by
itself is neither an interpreter nor a hierarchy theorem.
-/
import TreeCalculus.ReflPolyUniformCode

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rpu14DoubleBody (i : Nat) : FO :=
  .fork (.call i (.fork .leaf .leaf)) (.call i (.fork .leaf .leaf))

def rpu14DoubleDef : Nat → RptDef
  | 0 => .plain .leaf
  | n+1 => .plain (rpu14DoubleBody n)

def rpu14DoubleDefs : Nat → List RptDef
  | 0 => [rpu14DoubleDef 0]
  | n+1 => rpu14DoubleDefs n++[rpu14DoubleDef (n+1)]

def rpu14CallSt (p : RptPoly) : RptPoly :=
  .add (.add (.add (.c 1) (.c 1)) (.c 2)) (.comp p (.c 1))

def rpu14CallSz (p : RptPoly) : RptPoly := .add (.comp p (.c 1)) (.c 0)

def rpu14DoubleNext (σ : RptSig) : RptSig :=
  ⟨.add (.add (.add (rpu14CallSt σ.st) (rpu14CallSt σ.st)) (.c 1)) (.c 2),
    .add (.add (.add (rpu14CallSz σ.sz) (rpu14CallSz σ.sz)) (.c 1)) (.c 0),0⟩

def rpu14DoubleSig : Nat → RptSig
  | 0 => ⟨.add (.c 1) (.c 2),.add (.c 1) (.c 0),0⟩
  | n+1 => rpu14DoubleNext (rpu14DoubleSig n)

def rpu14DoubleSigs : Nat → List RptSig
  | 0 => [rpu14DoubleSig 0]
  | n+1 => rpu14DoubleSigs n++[rpu14DoubleSig (n+1)]

theorem rpu14DoubleDefs_length (n : Nat) : (rpu14DoubleDefs n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rpu14DoubleDefs,List.length_append,List.length_singleton,ih]

theorem rpu14DoubleSigs_length (n : Nat) : (rpu14DoubleSigs n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rpu14DoubleSigs,List.length_append,List.length_singleton,ih]

theorem rpu14DoubleSigs_last (n : Nat) : (rpu14DoubleSigs n)[n]?=some (rpu14DoubleSig n) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [rpu14DoubleSigs]
    rw [List.getElem?_append_right (by rw [rpu14DoubleSigs_length];exact Nat.le_refl _)]
    simp [rpu14DoubleSigs_length]

theorem rpu14DoubleDef_sig (sigs : List RptSig) (i : Nat) (σ : RptSig)
    (hi : sigs[i]?=some σ) (hc : σ.c=0) :
    rptDefSig sigs (.plain (rpu14DoubleBody i))=some (rpu14DoubleNext σ) := by
  simp [rpu14DoubleBody,rptDefSig,rptAn,hi,hc,rptZero,rptVSmul,rptVAdd,rptSplit,
    rptMulC,rpu14DoubleNext,rpu14CallSt,rpu14CallSz]

theorem rpu14Double_c (n : Nat) : (rpu14DoubleSig n).c=0 := by cases n <;> rfl

theorem rpu14Double_check (n : Nat) : rptCheck (rpu14DoubleDefs n)=some (rpu14DoubleSigs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact rptCheckAux_append (rpu14DoubleDefs n) (rpu14DoubleDef (n+1)) []
      (rpu14DoubleSigs n) (rpu14DoubleSig (n+1)) ih
      (rpu14DoubleDef_sig _ n _ (rpu14DoubleSigs_last n) (rpu14Double_c n))

theorem rpu14Double_degree (n : Nat) :
    (rpu14DoubleSig n).st.deg=0 ∧ (rpu14DoubleSig n).sz.deg=0 ∧ (rpu14DoubleSig n).c=0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [rpu14DoubleSig,rpu14DoubleNext,rpu14CallSt,rpu14CallSz,RptPoly.deg]

def rpu14DoubleOutput : Nat → Tree
  | 0 => leaf
  | n+1 => fork (rpu14DoubleOutput n) (rpu14DoubleOutput n)

theorem rpu14Double_output_size (n : Nat) : (rpu14DoubleOutput n).size+1=2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rpu14DoubleOutput,size,Nat.pow_succ]
    omega

def rpu14DoubleStep : Nat → Nat
  | 0 => 3
  | n+1 => 2*rpu14DoubleStep n+11

theorem rpu14Double_st_ev (n N : Nat) : (rpu14DoubleSig n).st.ev N=rpu14DoubleStep n := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    simp only [rpu14DoubleSig,rpu14DoubleNext,rpu14CallSt,RptPoly.ev,ih,rpu14DoubleStep]
    omega

theorem rpu14Double_step_coefficient (n : Nat) :
    (rpu14DoubleSig n).st.coef=rpu14DoubleStep n ∧ rpu14DoubleStep n+11=14*2^n := by
  have hclosed : ∀ k, rpu14DoubleStep k+11=14*2^k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [rpu14DoubleStep,Nat.pow_succ]
      omega
  have hcoef : (rpu14DoubleSig n).st.coef=rpu14DoubleStep n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hd := (rpu14Double_degree n).1
      simp only [rpu14DoubleSig,rpu14DoubleNext,rpu14CallSt,RptPoly.coef,hd,
        Nat.pow_zero,Nat.mul_one,ih,rpu14DoubleStep]
      omega
  exact ⟨hcoef,hclosed n⟩

theorem rpu14DoubleDefs_get (n i : Nat) (hi : i≤n) :
    (rpu14DoubleDefs n)[i]?=some (rpu14DoubleDef i) := by
  induction n with
  | zero =>
    have he : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hn : i≤n
    · rw [rpu14DoubleDefs,List.getElem?_append_left (by rw [rpu14DoubleDefs_length];omega)]
      exact ih hn
    · have he : i=n+1 := by omega
      subst i
      rw [rpu14DoubleDefs,List.getElem?_append_right (by rw [rpu14DoubleDefs_length];exact Nat.le_refl _)]
      simp [rpu14DoubleDefs_length]

theorem rpu14DoubleRun_aux (i : Nat) (P : List FO)
    (hP : ∀ j, j≤i → P[j]?=some ((rpu14DoubleDef j).body j)) (n s : Tree) :
    Run P [fork n s] ((rpu14DoubleDef i).body i) (rpu14DoubleOutput i) := by
  induction i generalizing n s with
  | zero => exact .caseFork (.var rfl) .leaf
  | succ i ih =>
    have hp := hP i (by omega)
    have hi := ih (fun j hj => hP j (by omega)) leaf leaf
    have hc : Run P [s,n,fork n s] (.call i (.fork .leaf .leaf)) (rpu14DoubleOutput i) :=
      .call (.fork .leaf .leaf) hp hi
    exact .caseFork (.var rfl) (.fork hc hc)

theorem rpu14Double_eval (i : Nat) (n s : Tree) :
    Eval (fxEntry (rptProg (rpu14DoubleDefs i)) i) (fork n s) (rpu14DoubleOutput i) := by
  have hd := rpu14DoubleDefs_get i i (Nat.le_refl _)
  apply (rpt_eval_iff (rpu14Double_check i) hd _ _).1
  apply rpu14DoubleRun_aux i
  intro j hj
  exact rptProg_get (rpu14DoubleDefs_get i j hj)

end Tree
end TreeCalculus

/-
# Charged compact source and compiled codes for the doubling family

**`rpu14Double_source_size`** gives the exact quadratic source-table size.
**`rpu14Double_compiled_size`** separately bounds the actual `fxEntry` tree
by the explicit quadratic **`rpu14CompiledEnvelope`**. Neither call sites
nor function tables inline their callees. Descriptor sizes include their
entire unary allowance via **`rpu14Descriptor_size`**.

Not proved here. The exponential-versus-polynomial coefficient obstruction
and an actual own-tier interpreter remain further obligations.
-/
import TreeCalculus.ReflPolyUniformFamily

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem rpu14DefsCode_append_one (ds : List RptDef) (d : RptDef) :
    (rpu14DefsCode (ds++[d])).size=(rpu14DefsCode ds).size+(rpu14DefCode d).size+1 := by
  induction ds with
  | nil => simp only [List.nil_append,rpu14DefsCode,size];omega
  | cons a ds ih => simp only [List.cons_append,rpu14DefsCode,size,ih];omega

theorem rpu14DoubleBody_code_size (i : Nat) : (rpu14FoCode (rpu14DoubleBody i)).size=2*i+52 := by
  simp only [rpu14DoubleBody,rpu14FoCode,size,rpu14Num_size]
  omega

theorem rpu14DoubleDef_code_size (n : Nat) :
    (rpu14DefCode (rpu14DoubleDef (n+1))).size=2*n+54 := by
  simp only [rpu14DoubleDef,rpu14DefCode,size,rpu14DoubleBody_code_size]
  omega

theorem rpu14Double_source_size (n : Nat) :
    (rpu14DefsCode (rpu14DoubleDefs n)).size=n*n+54*n+8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rpu14DoubleDefs,rpu14DefsCode_append_one,rpu14DoubleDef_code_size,ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem rpu14Descriptor_size (ds : List RptDef) (f d C : Nat) :
    (rpu14DescriptorCode ds f d C).size=(rpu14DefsCode ds).size+f+d+C+6 := by
  simp only [rpu14DescriptorCode,size,rpu14Num_size]
  omega

/-- The bound concerns the actual compiled function body, separately from source syntax. -/
theorem rpu14DoubleBodyT_size (i : Nat) :
    (bodyT ((rpu14DoubleDef i).body i)).size≤1000000*(i+1) := by
  cases i with
  | zero => decide +kernel
  | succ i =>
    simp only [rpu14DoubleDef,rpu14DoubleBody,RptDef.body,bodyT,comp,branch1,branch2,
      Expr.lam,Expr.abs,Expr.tri,nthT,size,rpu14Num_size]
    have hf : fstT.size≤100 := by decide +kernel
    have hs : sndT.size≤100 := by decide +kernel
    omega

theorem rpu14Sel_size (P : List FO) (K : Nat) (h : ∀ b∈P, (bodyT b).size≤K) :
    (sel P).size≤P.length*(K+3)+1 := by
  induction P with
  | nil => simp only [sel,size,List.length_nil,Nat.zero_mul,Nat.zero_add];omega
  | cons b P ih =>
    have hb := h b (by simp)
    have hp := ih (by intro e he;exact h e (by simp [he]))
    simp only [sel,size,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem rpu14Fix_size (f : Tree) : (fxFix f).size≤10*f.size+1000 := by
  simp only [fxFix,fxOmega,fxInner,Expr.lam,Expr.abs,Expr.ext,size]
  omega

theorem rpu14Compile_size (P : List FO) : (fxCompile P).size≤100*(sel P).size+10000 := by
  have h := rpu14Fix_size (Expr.lam ρ0 (Expr.abs (fxFE P)))
  change (fxFix (Expr.lam ρ0 (Expr.abs (fxFE P)))).size≤_
  simp only [fxFE,Expr.lam,Expr.abs,size] at h ⊢
  omega

theorem rpu14Comp_bodyT (b : FO) : (comp b).size≤(bodyT b).size := by
  simp only [bodyT,Expr.lam,Expr.abs,size]
  omega

theorem rpu14Entry_size (P : List FO) (f : Nat) (b : FO) (hb : P[f]?=some b) :
    (fxEntry P f).size≤(fxCompile P).size+(comp b).size+100 := by
  rw [fxEntry_eq hb]
  simp only [bodyArg,Expr.lam,Expr.ext,size]
  omega

def rpu14CompiledEnvelope (n : Nat) : Nat :=
  100*((n+1)*(1000000*(n+1)+3)+1)+1000000*(n+1)+10100

theorem rpu14Double_compiled_size (n : Nat) :
    (fxEntry (rptProg (rpu14DoubleDefs n)) n).size≤rpu14CompiledEnvelope n := by
  let P := rptProg (rpu14DoubleDefs n)
  have hlen : P.length=n+1 := by
    simp only [P,rptProg,rptProgAux_length,rpu14DoubleDefs_length]
  have hbodies : ∀ b∈P, (bodyT b).size≤1000000*(n+1) := by
    intro b hb
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hb
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have hin : i≤n := by rw [hlen] at hil;omega
    have hd := rptProg_get (rpu14DoubleDefs_get n i hin)
    change P[i]?=some ((rpu14DoubleDef i).body i) at hd
    rw [hi] at hd
    have he := Option.some.inj hd
    rw [he]
    exact Nat.le_trans (rpu14DoubleBodyT_size i) (Nat.mul_le_mul_left 1000000 (by omega))
  have hs := rpu14Sel_size P (1000000*(n+1)) hbodies
  rw [hlen] at hs
  have hc := rpu14Compile_size P
  have hd := rptProg_get (rpu14DoubleDefs_get n n (Nat.le_refl _))
  have he := rpu14Entry_size P n _ hd
  have hb := Nat.le_trans (rpu14Comp_bodyT ((rpu14DoubleDef n).body n)) (rpu14DoubleBodyT_size n)
  unfold rpu14CompiledEnvelope
  change (fxEntry P n).size≤_
  omega

end Tree
end TreeCalculus

/-
# Literal resource descriptors and their numerical contract

**`rpu14DescriptorDecode_code`** decodes the complete source table, entry,
degree and unary allowance. **`rpu14DescriptorCheck_spec`** characterizes a
computable checker that includes the actual compiler weight and both time
and output-size signatures. **`rpu14Descriptor_majorants`** derives the
advertised uniform coefficient bounds from those tests.

Not proved here. This checker is currently a host computation, not its
checked FO implementation. Its tests bound final output and rule count;
the all-rule interpreter additionally needs a derived intermediate-copy
majorant. No unchecked checker or peak-size oracle is used as an interpreter.
-/
import TreeCalculus.ReflPolyUniformEncoding

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Rpu14Descriptor where
  defs : List RptDef
  entry : Nat
  degree : Nat
  allowance : Nat

def rpu14DescriptorEncode (δ : Rpu14Descriptor) : Tree :=
  rpu14DescriptorCode δ.defs δ.entry δ.degree δ.allowance

def rpu14DescriptorDecode : Tree → Option Rpu14Descriptor
  | fork ds (fork f (fork d C)) => do
      return ⟨← rpu14DefsDecode ds,← rpu14NumDecode f,← rpu14NumDecode d,← rpu14NumDecode C⟩
  | _ => none

@[simp] theorem rpu14DescriptorDecode_code (δ : Rpu14Descriptor) :
    rpu14DescriptorDecode (rpu14DescriptorEncode δ)=some δ := by
  cases δ
  simp [rpu14DescriptorEncode,rpu14DescriptorCode,rpu14DescriptorDecode]

def rpu14DescriptorResource (d : Nat) (δ : Rpu14Descriptor) (σ : RptSig) : Prop :=
  δ.degree=d ∧ σ.st.deg≤d ∧ σ.sz.deg≤d ∧
    rptW (rptProg δ.defs)*σ.st.coef+18≤δ.allowance ∧ σ.sz.coef+σ.c≤δ.allowance

instance (d : Nat) (δ : Rpu14Descriptor) (σ : RptSig) :
    Decidable (rpu14DescriptorResource d δ σ) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def rpu14DescriptorCheck (d : Nat) (t : Tree) : Bool :=
  match rpu14DescriptorDecode t with
  | none => false
  | some δ =>
    match rptCheck δ.defs with
    | none => false
    | some sigs =>
      match sigs[δ.entry]? with
      | none => false
      | some σ => decide (rpu14DescriptorResource d δ σ)

theorem rpu14DescriptorCheck_spec (d : Nat) (t : Tree) :
    rpu14DescriptorCheck d t=true ↔ ∃ δ sigs σ,
      rpu14DescriptorDecode t=some δ ∧ rptCheck δ.defs=some sigs ∧
      sigs[δ.entry]?=some σ ∧ rpu14DescriptorResource d δ σ := by
  unfold rpu14DescriptorCheck
  cases hd : rpu14DescriptorDecode t with
  | none => simp
  | some δ =>
    cases hc : rptCheck δ.defs with
    | none => simp [hc]
    | some sigs =>
      cases hs : sigs[δ.entry]? with
      | none => simp [hc,hs]
      | some σ => simp [hc,hs]

theorem rpu14Descriptor_majorants {d : Nat} {δ : Rpu14Descriptor} {σ : RptSig}
    (h : rpu14DescriptorResource d δ σ) (N : Nat) :
    rptW (rptProg δ.defs)*σ.st.ev N+18≤δ.allowance*(N+1)^d ∧
      σ.sz.ev N+σ.c≤δ.allowance*(N+1)^d := by
  rcases h with ⟨_,hst,hsz,hcoef,hout⟩
  have hstp : (N+1)^σ.st.deg≤(N+1)^d := Nat.pow_le_pow_right (by omega) hst
  have hszp : (N+1)^σ.sz.deg≤(N+1)^d := Nat.pow_le_pow_right (by omega) hsz
  have ht := Nat.le_trans (RptPoly.ev_le σ.st N) (Nat.mul_le_mul_left σ.st.coef hstp)
  have hz := Nat.le_trans (RptPoly.ev_le σ.sz N) (Nat.mul_le_mul_left σ.sz.coef hszp)
  have h1 := RptPoly.one_le_pow N d
  constructor
  · calc
      rptW (rptProg δ.defs)*σ.st.ev N+18
          ≤rptW (rptProg δ.defs)*(σ.st.coef*(N+1)^d)+18 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _
      _ ≤(rptW (rptProg δ.defs)*σ.st.coef+18)*(N+1)^d := by
        rw [Nat.add_mul,Nat.mul_assoc]
        have hh := Nat.mul_le_mul_left 18 h1
        omega
      _ ≤δ.allowance*(N+1)^d := Nat.mul_le_mul_right _ hcoef
  · calc
      σ.sz.ev N+σ.c≤σ.sz.coef*(N+1)^d+σ.c := Nat.add_le_add_right hz _
      _ ≤(σ.sz.coef+σ.c)*(N+1)^d := by
        rw [Nat.add_mul]
        have hh := Nat.mul_le_mul_left σ.c h1
        omega
      _ ≤δ.allowance*(N+1)^d := Nat.mul_le_mul_right _ hout

theorem rpu14Descriptor_entry {d : Nat} {δ : Rpu14Descriptor} {sigs : List RptSig} {σ : RptSig}
    (hc : rptCheck δ.defs=some sigs) (hs : sigs[δ.entry]?=some σ)
    (hr : rpu14DescriptorResource d δ σ) (n : Tree) :
    ∃ r m, EvalC (fxEntry (rptProg δ.defs) δ.entry) (fork n leaf) r m ∧
      m≤δ.allowance*(n.size+1)^d ∧ r.size≤δ.allowance*(n.size+1)^d := by
  obtain ⟨r,m,he,ht,hz⟩ := rpt_poly_time hc hs n leaf
  have hb := rpu14Descriptor_majorants hr n.size
  simp only [size,Nat.mul_one] at hz
  exact ⟨r,m,he,Nat.le_trans ht hb.1,Nat.le_trans hz hb.2⟩

theorem rpu14Descriptor_padding (δ : Rpu14Descriptor) :
    δ.allowance+1≤(rpu14DescriptorEncode δ).size :=
  rpu14DescriptorCode_allowance δ.defs δ.entry δ.degree δ.allowance

theorem rpu14Descriptor_invalid (d : Nat) : rpu14DescriptorCheck d leaf=false := rfl

end Tree
end TreeCalculus

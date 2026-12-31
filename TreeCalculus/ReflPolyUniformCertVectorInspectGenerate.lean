/-
# Canonical source-only vector inspections

**`rpu14VectorZeroCertificate`**, **`rpu14VectorTailCertificate`**,
**`rpu14VectorUnitCertificate`**, **`rpu14VectorSumCertificate`** and
**`rpu14VectorSplitCertificate`** generate accepted finite-rule evidence for
every original successful coefficient inspection. Their emitted code contains
the literal vector fields and smaller certificate children, never host proofs.

Not proved here. Whole expression/table/peak/compiler/resource generation
and all-source runtime admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertVectorGenerate
import TreeCalculus.ReflPolyUniformCertVectorInspect

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14VectorInspectSlots (rules : List Rpu14Schema) (base : Nat) : Prop :=
  ∀ i schema, rpu14VectorInspectRules[i]?=some schema → rules[base+i]?=some schema

def rpu14VectorZeroCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14VectorInspectSlots rules base) : ∀ cs : List Nat,
    Rpu14CertProof rules (rpu14Claim 20 [rpu14VectorCode cs] (rptB (rptZero cs)))
  | [] => rpu14CertSeal (h 0 _ rfl) [] rfl [] rfl
  | 0::cs => by
    have p := rpu14VectorZeroCertificate h cs
    exact rpu14CertSeal (h 1 _ rfl) [rpu14VectorCode cs,rptB (rptZero cs)] rfl [rpu14CertPack p] rfl
  | (c+1)::cs => rpu14CertSeal (h 2 _ rfl) [num c,rpu14VectorCode cs] rfl [] rfl

def rpu14VectorTailCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14VectorInspectSlots rules base) (cs out : List Nat) (ht : rptTl cs=some out) :
    Rpu14CertProof rules (rpu14Claim 21 [rpu14VectorCode cs] (rpu14VectorCode out)) := by
  cases cs with
  | nil =>
    simp only [rptTl,Option.some.injEq] at ht
    subst out
    exact rpu14CertSeal (h 3 _ rfl) [] rfl [] rfl
  | cons c cs =>
    cases c with
    | zero =>
      simp only [rptTl,Option.some.injEq] at ht
      subst out
      exact rpu14CertSeal (h 4 _ rfl) [rpu14VectorCode cs] rfl [] rfl
    | succ c => cases ht

def rpu14VectorUnitCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14VectorInspectSlots rules base) : ∀ i,
    Rpu14CertProof rules (rpu14Claim 22 [num i] (rpu14VectorCode (rptUnit i)))
  | 0 => rpu14CertSeal (h 5 _ rfl) [] rfl [] rfl
  | i+1 => by
    have p := rpu14VectorUnitCertificate h i
    exact rpu14CertSeal (h 6 _ rfl) [num i,rpu14VectorCode (rptUnit i)] rfl [rpu14CertPack p] rfl

def rpu14VectorSumCertificate {rules : List Rpu14Schema} {base : Nat}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule)
    (h : rpu14VectorInspectSlots rules base) : ∀ cs : List Nat,
    Rpu14CertProof rules (rpu14Claim 23 [rpu14VectorCode cs] (num (rpu14PeakSum cs)))
  | [] => rpu14CertSeal (h 7 _ rfl) [] rfl [] rfl
  | c::cs => by
    have p := rpu14VectorSumCertificate h0 h1 h cs
    have pa := rpu14AddCertificate h0 h1 c (rpu14PeakSum cs)
    exact rpu14CertSeal (h 8 _ rfl)
      [num c,rpu14VectorCode cs,num (rpu14PeakSum cs),num (c+rpu14PeakSum cs)] rfl
      [rpu14CertPack p,rpu14CertPack pa] rfl

def rpu14VectorSplitCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14VectorInspectSlots rules base) (cs : List Nat) :
    Rpu14CertProof rules (rpu14Claim 24 [rpu14VectorCode cs]
      (rpu14FrameList [num (rptSplit cs).1,rpu14VectorCode (rptSplit cs).2])) := by
  cases cs with
  | nil => exact rpu14CertSeal (h 9 _ rfl) [] rfl [] rfl
  | cons c cs => exact rpu14CertSeal (h 10 _ rfl) [num c,rpu14VectorCode cs] rfl [] rfl

end Tree
end TreeCalculus

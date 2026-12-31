/-
# A computable intermediate-value analysis

**`rpu14PeakDef`** computes a separate intermediate-value majorant alongside
the original result signature. It includes all retained environment fields,
normal and safe case bindings, foreign function bodies, and the accumulated
safe result of every fold. **`rpu14PeakCheck`** computes these bounds from
the complete checked definition table.

Not proved here. Semantic soundness of this additional analysis is a
separate theorem still required before a descriptor may rely on its bounds.
Its degree is separate from the original entry time/output degrees; no
coverage equality between those two degree conventions is asserted.
-/
import TreeCalculus.ReflPolyUniformCompilerTrace

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Rpu14PeakSig where
  normal : RptPoly
  safe : Nat
  deriving DecidableEq

/-- Scalar coefficient sum; this analysis charges all retained environment data. -/
def rpu14PeakSum : List Nat → Nat
  | [] => 0
  | c::cs => c+rpu14PeakSum cs

def rpu14PeakPlus (a b : Rpu14PeakSig) : Rpu14PeakSig :=
  ⟨.add a.normal b.normal,a.safe+b.safe⟩

def rpu14PeakAn (sigs : List RptSig) (peaks : List Rpu14PeakSig) :
    List RptK → FO → Option Rpu14PeakSig
  | Γ,.var i =>
      match Γ[i]? with
      | some .nrm | some .sf => some ⟨.c 0,1⟩
      | _ => none
  | _,.leaf => some ⟨.c 0,1⟩
  | Γ,.stem e => do
      let p ← rpu14PeakAn sigs peaks Γ e
      return ⟨.add p.normal (.c 1),p.safe⟩
  | Γ,.fork a b => do
      let p ← rpu14PeakAn sigs peaks Γ a
      let q ← rpu14PeakAn sigs peaks Γ b
      return ⟨.add (.add p.normal q.normal) (.c 1),p.safe+q.safe⟩
  | Γ,.case e a b c => do
      let (_,ze,ce) ← rptAn sigs Γ e
      let p ← rpu14PeakAn sigs peaks Γ e
      let p0 ← rpu14PeakAn sigs peaks Γ a
      if rptZero ce then
        let p1 ← rpu14PeakAn sigs peaks (.nrm::Γ) b
        let p2 ← rpu14PeakAn sigs peaks (.nrm::.nrm::Γ) c
        return ⟨.add (.add (.add (.add p.normal p0.normal)
          (.comp p1.normal (rptNb ze))) (.comp p2.normal (rptNb ze)))
          (rptMulC (p1.safe+p2.safe) (.add ze (.c 1))),
          p.safe+p0.safe+p1.safe+p2.safe⟩
      else
        let p1 ← rpu14PeakAn sigs peaks (.sf::Γ) b
        let p2 ← rpu14PeakAn sigs peaks (.sf::.sf::Γ) c
        return ⟨.add (.add (.add (.add p.normal p0.normal) p1.normal) p2.normal)
          (rptMulC (p1.safe+p2.safe) (.add p.normal (.c 2))),
          p.safe+p0.safe+(p1.safe+p2.safe)*(p.safe+1)⟩
  | Γ,.call f (.fork en es) => do
      let (_,zn,cn) ← rptAn sigs Γ en
      let (_,zs,cs) ← rptAn sigs Γ es
      let pn ← rpu14PeakAn sigs peaks Γ en
      let ps ← rpu14PeakAn sigs peaks Γ es
      let pf ← peaks[f]?
      if rptZero cn then
        return ⟨.add (.add (.add (.add pn.normal ps.normal) (.comp pf.normal zn))
          (rptMulC pf.safe zs)) (.c 1),pn.safe+ps.safe+pf.safe*rpu14PeakSum cs⟩
      else none
  | _,.call _ _ => none

def rpu14PeakFoldD (p0 p1 p2 : Rpu14PeakSig) : Nat := p0.safe+p1.safe+p2.safe+10

def rpu14PeakFoldA (p0 p1 p2 : Rpu14PeakSig) : RptPoly :=
  .add (.add (.add p0.normal p1.normal) p2.normal) (.add (.mul (.c 20) .x) (.c 100))

def rpu14PeakDef (sigs : List RptSig) (peaks : List Rpu14PeakSig) :
    RptDef → Option Rpu14PeakSig
  | .plain e => do
      let p ← rpu14PeakAn sigs peaks [.sf,.nrm,.no] e
      return ⟨.add p.normal (rptMulC p.safe (.add (.mul (.c 2) .x) (.c 5))),2*p.safe⟩
  | .fold f0 f1 f2 _ _ _ => do
      let σ0 ← sigs[f0]?
      let σ1 ← sigs[f1]?
      let σ2 ← sigs[f2]?
      let p0 ← peaks[f0]?
      let p1 ← peaks[f1]?
      let p2 ← peaks[f2]?
      let D := rpu14PeakFoldD p0 p1 p2
      return ⟨.add (.mul (.mul (.add (.mul (.c 2) .x) (.c 1)) (.c D))
        (rptFoldZ σ0 σ1 σ2)) (rpu14PeakFoldA p0 p1 p2),D⟩

def rpu14PeakCheckAux : List RptSig → List Rpu14PeakSig → List RptDef → Option (List Rpu14PeakSig)
  | _,peaks,[] => some peaks
  | sigs,peaks,d::ds => do
      let σ ← rptDefSig sigs d
      let p ← rpu14PeakDef sigs peaks d
      rpu14PeakCheckAux (sigs++[σ]) (peaks++[p]) ds

def rpu14PeakCheck (defs : List RptDef) : Option (List Rpu14PeakSig) :=
  rpu14PeakCheckAux [] [] defs

/-- The desired operational meaning, including every retained environment. -/
def rpu14PeakSem (P : List FO) (f : Nat) (p : Rpu14PeakSig) : Prop :=
  ∃ body, P[f]?=some body ∧ ∀ n s r k w (h : gcRunC P [fork n s] body r k w),
    rpu14SourceCovered h (p.normal.ev n.size+p.safe*s.size)

theorem rpu14An_value_bound {P : List FO} {sigs : List RptSig}
    (hσ : ∀ f σ, sigs[f]?=some σ → rptFnSem P f σ)
    {Γ : List RptK} {e : FO} {st sz : RptPoly} {cs : List Nat}
    (ha : rptAn sigs Γ e=some (st,sz,cs)) {N : Nat} {env : List Tree}
    (hE : rptEnvOK Γ N env) {r k w} (h : gcRunC P env e r k w) :
    r.size≤sz.ev N+rptWt cs env := by
  obtain ⟨r',k',w',h',_,hz⟩ := rptAn_sound hσ e Γ st sz cs ha N env hE
  have he := Eval.det (gcSim h).eval (gcSim h').eval
  rw [he]
  exact hz

theorem rpu14PeakSum_weight (cs : List Nat) (env : List Tree) :
    rptWt cs env≤rpu14PeakSum cs*(encEnv env).size := by
  induction cs generalizing env with
  | nil => simp only [rptWt_nil,rpu14PeakSum,Nat.zero_mul];exact Nat.le_refl _
  | cons c cs ih =>
    cases env with
    | nil => simp only [rptWt_nil_r];exact Nat.zero_le _
    | cons t env =>
      have ht : t.size≤(encEnv (t::env)).size := by simp only [encEnv,size];omega
      have he : (encEnv env).size≤(encEnv (t::env)).size := by simp only [encEnv,size];omega
      have h1 := Nat.mul_le_mul_left c ht
      have h2 := Nat.le_trans (ih env) (Nat.mul_le_mul_left (rpu14PeakSum cs) he)
      simp only [rptWt_cons,rpu14PeakSum,Nat.add_mul]
      exact Nat.add_le_add h1 h2

end Tree
end TreeCalculus

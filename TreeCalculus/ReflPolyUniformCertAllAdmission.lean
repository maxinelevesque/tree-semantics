/-
# Actual all-source uniform interpreter admission and exact output

**`rpu14All_admission_sound`** validates every accepted descriptor against
the original source/peak/compiler resource relation.
**`rpu14All_valid_iff`** identifies the actual assembled interpreter output
with its literally named fxEntry. **`rpu14All_source_admitted`** supplies one
source-only certificate for every checked entry with sufficient explicit
grade and unary allowance, uniformly for every normal runtime input.

Not proved here. The copying/folding nonvacuity, degree corollary and fresh
accepted diagonal strictness are separate exports.
-/
import TreeCalculus.ReflPolyUniformCertTheoryKit
import TreeCalculus.ReflPolyUniformCertUExamples

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14Uniform (d : Nat) : Tree := rpu14UTree rpu14AllRules d

theorem rpu14All_admission_sound (d : Nat) (n : Tree)
    (ha : rpu14UAccept rpu14AllRules d n=true) :
    rpu14RootResource (rpu14FrameAt 1 n) (rpu14FrameAt 2 n) (num d)
      (rpu14FrameAt 3 n) (rpu14FrameAt 4 n) := by
  have hh := Bool.and_eq_true_iff.mp ha
  have hb := (rpu14URoot_binding d n).mp hh.2
  have hs := rpu14Schemas_sound rpu14All_rules_sound (rpu14FrameAt 0 n) (rpu14FrameAt 0 n) hh.1 hb.2.1
  rw [hb.2.2] at hs
  exact (rpu14AllMeaning_root _ _ _ _ _).mp hs

theorem rpu14All_valid_eval {d : Nat} {n : Tree}
    (ha : rpu14UAccept rpu14AllRules d n=true) (s : Tree) :
    ∃ r, Eval (rpu14Uniform d) (fork n s) r ∧
      Eval (rpu14FrameAt 4 n) (fork (rpu14FrameAt 5 n) leaf) r ∧
      r.size≤rpu14UClockValue d n := by
  obtain ⟨r,k,hb,hk,he,hz⟩ := rpu14U_resource_bound (rpu14All_admission_sound d n ha)
  have hbody := rpu14UBody_valid_run rpu14AllRules d
    (env:=[s,n,fork n s]) (i:=1) rfl ha hb hk
  refine ⟨r,?_,he,hz⟩
  apply (rpt_eval_iff (rpu14U_analysis rpu14AllRules d).1
    (rpu14U_entry_lookup rpu14AllRules d) _ _).1
  exact .caseFork (.var rfl) hbody

theorem rpu14All_valid_iff {d : Nat} {n : Tree}
    (ha : rpu14UAccept rpu14AllRules d n=true) (s r : Tree) :
    Eval (rpu14Uniform d) (fork n s) r ↔
      Eval (rpu14FrameAt 4 n) (fork (rpu14FrameAt 5 n) leaf) r := by
  obtain ⟨r0,hu,hf,hz⟩ := rpu14All_valid_eval ha s
  constructor
  · intro h
    have he := h.det hu
    exact he.symm ▸ hf
  · intro h
    have he := h.det hf
    exact he.symm ▸ hu

theorem rpu14All_source_admitted {ds : List RptDef} {ss : List RptSig} {ps : List Rpu14PeakSig}
    {f d C : Nat} {σ : RptSig} {p : Rpu14PeakSig}
    (hc : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps)
    (hσ : ss[f]?=some σ) (hpk : ps[f]?=some p)
    (hd : rpu14SourceGrade σ p≤d) (hC : rpu14SourceCoefficient (rptProg ds) σ p≤C) :
    ∃ certificate : Tree, (∃ payload, certificate=fork rpu14ProofMarker payload) ∧
      ∀ x s, rpu14UAccept rpu14AllRules d
        (rpu14VerticalInput certificate (rpu14DefsCode ds) (num f) (num C) (fxEntry (rptProg ds) f) x)=true ∧
      ∀ r, Eval (rpu14Uniform d)
        (fork (rpu14VerticalInput certificate (rpu14DefsCode ds) (num f) (num C) (fxEntry (rptProg ds) f) x) s) r ↔
        Eval (fxEntry (rptProg ds) f) (fork x leaf) r := by
  obtain ⟨body,hbody,hsem⟩ := rptCheck_sound hc f σ hσ
  let cert := rpu14ResourceCertificate rpu14AllKit ds ss ps f σ p body d C hc hp hσ hpk hbody hd hC
  refine ⟨cert.code,cert.node,?_⟩
  intro x s
  have ha := rpu14U_certificate_accept cert x
  refine ⟨ha,?_⟩
  intro r
  exact rpu14All_valid_iff ha s r

theorem rpu14All_canonical_descriptor {ds : List RptDef} {ss : List RptSig} {f : Nat} {σ : RptSig}
    (hc : rptCheck ds=some ss) (hσ : ss[f]?=some σ) :
    ∃ ps p certificate, rpu14PeakCheck ds=some ps ∧ ps[f]?=some p ∧
      ∀ x s r, Eval (rpu14Uniform (rpu14SourceGrade σ p))
        (fork (rpu14VerticalInput certificate (rpu14DefsCode ds) (num f)
          (num (rpu14SourceCoefficient (rptProg ds) σ p)) (fxEntry (rptProg ds) f) x) s) r ↔
        Eval (fxEntry (rptProg ds) f) (fork x leaf) r := by
  obtain ⟨ps,hp,hlen⟩ := rpu14PeakCheck_total hc
  have hf := (List.getElem?_eq_some_iff.mp hσ).1
  have hfl : f<ps.length := by omega
  have hpk : ps[f]?=some ps[f] := List.getElem?_eq_getElem hfl
  obtain ⟨cert,hnode,ha⟩ := rpu14All_source_admitted hc hp hσ hpk (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨ps,ps[f],cert,hp,hpk,fun x s r => (ha x s).2 r⟩

end Tree
end TreeCalculus

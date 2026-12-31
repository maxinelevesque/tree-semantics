/-
# Soundness of literal finite Horn certificates

**`rpu14Schemas_sound`** derives the root's meaning from the actual complete
local-check verdict and sound finite constructor rules. Every premise is
read from a literal smaller child subtree with an authenticated conclusion;
neither a host proof of root validity nor an execution-dependent witness is
an input to the compiled checker.

Not proved here. The source-analysis and literal-compiler rules must still
be instantiated and proved sound, and their canonical certificates generated.
-/
import TreeCalculus.ReflPolyUniformCertSchema

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

inductive Rpu14Subtree : Tree → Tree → Prop where
  | refl (t) : Rpu14Subtree t t
  | stem {t u} : Rpu14Subtree t u → Rpu14Subtree t (Tree.stem u)
  | left {t u v} : Rpu14Subtree t u → Rpu14Subtree t (fork u v)
  | right {t u v} : Rpu14Subtree t v → Rpu14Subtree t (fork u v)

theorem rpu14Subtree_trans {a b c} (hab : Rpu14Subtree a b) (hbc : Rpu14Subtree b c) :
    Rpu14Subtree a c := by
  revert hab
  induction hbc with
  | refl => intro hab;exact hab
  | stem _ ih => intro hab;exact .stem (ih hab)
  | left _ ih => intro hab;exact .left (ih hab)
  | right _ ih => intro hab;exact .right (ih hab)

theorem rpu14Subtree_size {a b} (h : Rpu14Subtree a b) : a.size≤b.size := by
  induction h with
  | refl => exact Nat.le_refl _
  | stem _ ih => simp only [size];omega
  | left _ ih => simp only [size];omega
  | right _ ih => simp only [size];omega

theorem rpu14Proj_subtree (m : RptMode) (t : Tree) : Rpu14Subtree (rptProj m t) t := by
  cases m with
  | keep => exact .refl t
  | fst => cases t with
    | leaf => exact .refl _
    | stem t => exact .stem (.refl _)
    | fork u v => exact .left (.refl _)
  | snd => cases t with
    | leaf => exact .refl _
    | stem t => exact .stem (.refl _)
    | fork u v => exact .right (.refl _)

theorem rpu14FrameAt_subtree (i : Nat) (t : Tree) : Rpu14Subtree (rpu14FrameAt i t) t := by
  induction i generalizing t with
  | zero => exact rpu14Subtree_trans (rpu14Proj_subtree .snd _) (rpu14Proj_subtree .fst t)
  | succ i ih => exact rpu14Subtree_trans (ih _) (rpu14Proj_subtree .snd t)

theorem rpu14CertAll_local {pred parameter t} (h : rpu14CertAllValue pred parameter t=true) :
    pred.value (fork t parameter)=true := by
  cases t with
  | leaf => exact h
  | stem t => exact (Bool.and_eq_true_iff.mp h).2
  | fork u v => exact (Bool.and_eq_true_iff.mp h).2

theorem rpu14CertAll_subtree {pred parameter a b} (hab : Rpu14Subtree a b)
    (h : rpu14CertAllValue pred parameter b=true) : rpu14CertAllValue pred parameter a=true := by
  revert h
  induction hab with
  | refl => intro h;exact h
  | stem _ ih => intro h;exact ih (Bool.and_eq_true_iff.mp h).1
  | left _ ih => intro h;exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  | right _ ih => intro h;exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

def rpu14CertLabel (t : Tree) : Tree := rpu14DecodeValue (rpu14FrameAt 0 (rptProj .snd t))
def rpu14CertAssignment (t : Tree) (i : Nat) : Tree :=
  rpu14DecodeValue (rpu14FrameAt i (rpu14FrameAt 2 (rptProj .snd t)))
def rpu14CertChild (t : Tree) (i : Nat) : Tree :=
  rpu14FrameAt i (rpu14FrameAt 3 (rptProj .snd t))

theorem rpu14Pattern_term (p : Rpu14Pattern) (t parameter : Tree) :
    p.term.value (fork t parameter)=p.value (rpu14CertAssignment t) := by
  induction p with
  | var i =>
    simp only [Rpu14Pattern.term,rpu14CertVariableTerm,Rpu14CertTerm.value,
      rpu14FrameTermAt_value,rpu14CertFieldsTerm,rpu14CertPayloadTerm,rpu14CertNodeTerm,
      rpu14CertAssignment,Rpu14Pattern.value,rptProj]
  | leaf => rfl
  | stem p ih => exact congrArg Tree.stem ih
  | fork a b iha ihb => change fork _ _=fork _ _;rw [iha,ihb]

theorem rpu14CertConclusion_value (t : Rpu14CertTerm) (n : Tree) :
    (rpu14CertConclusionTerm t).value n=rpu14CertLabel (t.value n) := by
  simp only [rpu14CertConclusionTerm,Rpu14CertTerm.value,rpu14FrameTermAt_value,rpu14CertLabel]

theorem rpu14CertChild_value (i : Nat) (t parameter : Tree) :
    (rpu14FrameTermAt i rpu14CertChildrenTerm).value (fork t parameter)=rpu14CertChild t i := by
  simp only [rpu14FrameTermAt_value,rpu14CertChildrenTerm,rpu14CertPayloadTerm,
    rpu14CertNodeTerm,Rpu14CertTerm.value,rpu14CertChild,rptProj]

theorem rpu14PredAll_true (ps : List Rpu14CertPred) (n : Tree) :
    (rpu14PredAll ps).value n=true ↔ ∀ p, p∈ps → p.value n=true := by
  induction ps with
  | nil => simp [rpu14PredAll,Rpu14CertPred.value]
  | cons p ps ih =>
    simp only [rpu14PredAll,Rpu14CertPred.value,Bool.and_eq_true,ih,List.mem_cons]
    constructor
    · rintro ⟨hp,hps⟩ q (rfl|hq)
      · exact hp
      · exact hps q hq
    · intro h
      exact ⟨h p (Or.inl rfl),fun q hq => h q (Or.inr hq)⟩

theorem rpu14PredAny_true (ps : List Rpu14CertPred) (n : Tree) :
    (rpu14PredAny ps).value n=true ↔ ∃ p, p∈ps ∧ p.value n=true := by
  induction ps with
  | nil => simp [rpu14PredAny,Rpu14CertPred.value]
  | cons p ps ih =>
    simp only [rpu14PredAny,Rpu14CertPred.value,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (hp|⟨q,hq,hv⟩)
      · exact ⟨p,Or.inl rfl,hp⟩
      · exact ⟨q,Or.inr hq,hv⟩
    · rintro ⟨q,(rfl|hq),hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨q,hq,hv⟩

theorem rpu14CertIsNode_true (t : Rpu14CertTerm) (n : Tree) :
    (rpu14CertIsNode t).value n=true ↔ ∃ payload, t.value n=fork rpu14ProofMarker payload := by
  change (decide (t.value n=(Rpu14CertTerm.fork (.proj .fst t) (.proj .snd t)).value n) &&
    decide ((Rpu14CertTerm.proj .fst t).value n=(Rpu14CertTerm.literal rpu14ProofMarker).value n))=true ↔ _
  constructor
  · intro h
    have hh := Bool.and_eq_true_iff.mp h
    have ht := of_decide_eq_true hh.1
    have hl := of_decide_eq_true hh.2
    change t.value n=fork (rptProj .fst (t.value n)) (rptProj .snd (t.value n)) at ht
    change rptProj .fst (t.value n)=rpu14ProofMarker at hl
    exact ⟨rptProj .snd (t.value n),by simpa only [hl] using ht⟩
  · rintro ⟨payload,ht⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      change t.value n=fork (rptProj .fst (t.value n)) (rptProj .snd (t.value n))
      rw [ht]
      rfl
    · apply decide_eq_true
      change rptProj .fst (t.value n)=rpu14ProofMarker
      rw [ht]
      rfl

theorem rpu14Schema_local {schema : Rpu14Schema} {tag : Nat} {t parameter : Tree}
    (h : (rpu14Schema_pred tag schema).value (fork t parameter)=true) :
    rpu14CertLabel t=schema.conclusion.value (rpu14CertAssignment t) ∧
      ∀ j p, schema.premises[j]?=some p →
        (∃ payload, rpu14CertChild t j=fork rpu14ProofMarker payload) ∧
          rpu14CertLabel (rpu14CertChild t j)=p.value (rpu14CertAssignment t) := by
  unfold rpu14Schema_pred at h
  have hs := (rpu14PredAll_true _ _).mp h
  constructor
  · have hc := hs (.equal (rpu14CertConclusionTerm rpu14CertNodeTerm) schema.conclusion.term) (by simp)
    have he := of_decide_eq_true hc
    rw [rpu14CertConclusion_value,rpu14Pattern_term] at he
    exact he
  · intro j p hj
    have hm : (p,j)∈schema.premises.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hj
    have hp := hs (rpu14PredAll (schema.premises.zipIdx.map (fun pr =>
      .conj (rpu14CertIsNode (rpu14FrameTermAt pr.2 rpu14CertChildrenTerm))
        (.equal (rpu14CertConclusionTerm (rpu14FrameTermAt pr.2 rpu14CertChildrenTerm)) pr.1.term)))) (by simp)
    have hc := (rpu14PredAll_true _ _).mp hp _ (List.mem_map.mpr ⟨(p,j),hm,rfl⟩)
    have hn := (Bool.and_eq_true_iff.mp hc).1
    have he := (Bool.and_eq_true_iff.mp hc).2
    refine ⟨?_,?_⟩
    · simpa only [rpu14CertChild_value] using (rpu14CertIsNode_true _ _).mp hn
    · have heq := of_decide_eq_true he
      simpa only [rpu14CertConclusion_value,rpu14CertChild_value,rpu14Pattern_term] using heq

theorem rpu14Schemas_sound {rules : List Rpu14Schema} {S : Tree → Prop}
    (hRules : ∀ rule, rule∈rules → rule.Sound S) (tree parameter : Tree)
    (hAll : rpu14CertAllValue (rpu14Schemas_pred rules) parameter tree=true)
    (hNode : ∃ payload, tree=fork rpu14ProofMarker payload) : S (rpu14CertLabel tree) := by
  have main : ∀ M tree, tree.size<M →
      rpu14CertAllValue (rpu14Schemas_pred rules) parameter tree=true →
      (∃ payload, tree=fork rpu14ProofMarker payload) → S (rpu14CertLabel tree) := by
    intro M
    induction M with
    | zero => intro tree hm;omega
    | succ M ih =>
      intro t ht hall hnode
      have hlocal := rpu14CertAll_local hall
      have hn : (rpu14CertIsNode rpu14CertNodeTerm).value (fork t parameter)=true :=
        (rpu14CertIsNode_true _ _).mpr hnode
      have hchoice : (rpu14PredAny (rules.zipIdx.map (fun rs => rpu14Schema_pred rs.2 rs.1))).value
          (fork t parameter)=true := by
        simpa only [rpu14Schemas_pred,Rpu14CertPred.value,hn,Bool.not_true,Bool.false_or] using hlocal
      obtain ⟨p,hp,hpv⟩ := (rpu14PredAny_true _ _).mp hchoice
      obtain ⟨⟨rule,tag⟩,hmem,rfl⟩ := List.mem_map.mp hp
      have hmatch := rpu14Schema_local hpv
      rw [hmatch.1]
      apply hRules rule (List.fst_mem_of_mem_zipIdx hmem) (rpu14CertAssignment t)
      intro premise hpr
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hpr
      have hc := hmatch.2 j premise hj
      have hsub : Rpu14Subtree (rpu14CertChild t j) t :=
        rpu14Subtree_trans (rpu14FrameAt_subtree j _) (rpu14Subtree_trans
          (rpu14FrameAt_subtree 3 _) (rpu14Proj_subtree .snd t))
      have hsmall : (rpu14CertChild t j).size<M := by
        obtain ⟨payload,hpayload⟩ := hnode
        have hb : (rpu14CertChild t j).size≤(rptProj .snd t).size :=
          rpu14Subtree_size (rpu14Subtree_trans (rpu14FrameAt_subtree j _) (rpu14FrameAt_subtree 3 _))
        rw [hpayload] at ht hb ⊢
        simp only [rptProj,size] at ht hb
        omega
      have hcS := ih _ hsmall (rpu14CertAll_subtree hsub hall) hc.1
      rw [hc.2] at hcS
      exact hcS
  exact main (tree.size+1) tree (by omega) hAll hNode

end Tree
end TreeCalculus

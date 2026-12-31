/-
# Syntax bounds for the original source checker

`r15Grade_an` bounds both actual source degrees, including safe inspection.
The rank counts compositions, ignoring literal sizes and numerical indices.

Not proved here. Independent peak bounds and assembled diagonal strictness
are in the subsequent modules.
-/
import TreeCalculus.ReflPolyUniformDegree
import TreeCalculus.ReflPolyUniformHierarchy

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- A compositional exponent, independent of checker output. -/
def r15GradeRank : FO → Nat
  | .var _ | .leaf => 1
  | .stem e => r15GradeRank e
  | .fork a b => max (r15GradeRank a) (r15GradeRank b)
  | .case e a b c => r15GradeRank e + max (r15GradeRank a) (max (r15GradeRank b) (r15GradeRank c))
  | .call _ e => r15GradeRank e + 1

def r15GradeDefRank : RptDef → Nat
  | .plain e => r15GradeRank e
  | .fold _ _ _ _ _ _ => 2

theorem r15Grade_rank_pos (e : FO) : 1 ≤ r15GradeRank e := by
  induction e <;> simp only [r15GradeRank] <;> omega

def r15GradeSourcePrefix (ss : List RptSig) (B : Nat) : Prop :=
  ∀ (f : Nat) (σ : RptSig), ss[f]?=some σ → σ.st.deg≤B ∧ σ.sz.deg≤B

/-- Degree envelope of one expression, not its computed analysis. -/
def r15GradeE (B : Nat) (e : FO) : Nat := B ^ r15GradeRank e

theorem r15Grade_one {B : Nat} (hB : 2≤B) (e : FO) : 1≤r15GradeE B e :=
  by
    have h := Nat.pow_le_pow_right (show 1≤B by omega) (Nat.zero_le (r15GradeRank e))
    simpa only [r15GradeE,Nat.pow_zero] using h

theorem r15Grade_base {B : Nat} (hB : 2≤B) (e : FO) : B≤r15GradeE B e := by
  have h := Nat.pow_le_pow_right (show 1≤B by omega) (r15Grade_rank_pos e)
  simpa only [r15GradeE,Nat.pow_one] using h

theorem r15Grade_fork {B : Nat} (hB : 2≤B) (a b : FO) :
    r15GradeE B a≤r15GradeE B (.fork a b) ∧ r15GradeE B b≤r15GradeE B (.fork a b) := by
  exact ⟨Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _),
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)⟩

/-- The normal-case multiplication is paid by addition of syntax ranks. -/
theorem r15Grade_case {B : Nat} (hB : 2≤B) (e a b c : FO) :
    r15GradeE B e≤r15GradeE B (.case e a b c) ∧
    r15GradeE B a≤r15GradeE B (.case e a b c) ∧
    r15GradeE B b≤r15GradeE B (.case e a b c) ∧
    r15GradeE B c≤r15GradeE B (.case e a b c) ∧
    r15GradeE B b*r15GradeE B e≤r15GradeE B (.case e a b c) ∧
    r15GradeE B c*r15GradeE B e≤r15GradeE B (.case e a b c) := by
  have hb : r15GradeRank b≤max (r15GradeRank a) (max (r15GradeRank b) (r15GradeRank c)) := by omega
  have hc : r15GradeRank c≤max (r15GradeRank a) (max (r15GradeRank b) (r15GradeRank c)) := by omega
  unfold r15GradeE
  simp only [r15GradeRank]
  refine ⟨Nat.pow_le_pow_right (by omega) (by omega),
    Nat.pow_le_pow_right (by omega) (by omega),
    Nat.pow_le_pow_right (by omega) (by omega),
    Nat.pow_le_pow_right (by omega) (by omega),?_,?_⟩
  · rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem r15Grade_call {B : Nat} (hB : 2≤B) (f : Nat) (en es : FO) :
    r15GradeE B en≤r15GradeE B (.call f (.fork en es)) ∧
    r15GradeE B es≤r15GradeE B (.call f (.fork en es)) ∧
    B*r15GradeE B en≤r15GradeE B (.call f (.fork en es)) := by
  unfold r15GradeE
  simp only [r15GradeRank]
  refine ⟨Nat.pow_le_pow_right (by omega) (by omega),
    Nat.pow_le_pow_right (by omega) (by omega),?_⟩
  rw [Nat.mul_comm,←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Successful source analysis is bounded for arbitrary normal/safe contexts. -/
theorem r15Grade_an (ss : List RptSig) (B : Nat) (hB : 2≤B)
    (hss : r15GradeSourcePrefix ss B) :
    ∀ (e : FO) (Γ : List RptK) (st sz : RptPoly) (cs : List Nat),
      rptAn ss Γ e=some (st,sz,cs) → st.deg≤r15GradeE B e ∧ sz.deg≤r15GradeE B e
  | .var i,Γ,st,sz,cs,h => by
    cases hi : Γ[i]? with
    | none => simp [rptAn,hi] at h
    | some kd =>
      cases kd <;> simp [rptAn,hi] at h
      all_goals
        obtain ⟨rfl,rfl,rfl⟩ := h
        simp only [r15GradeE,r15GradeRank,RptPoly.deg,Nat.pow_one]
        constructor <;> omega
  | .leaf,Γ,st,sz,cs,h => by
    simp only [rptAn,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [RptPoly.deg,r15GradeE,r15GradeRank]
  | .stem e,Γ,st,sz,cs,h => by
    cases he : rptAn ss Γ e with
    | none => simp [rptAn,he] at h
    | some v =>
      obtain ⟨s,z,c⟩ := v
      have ih := r15Grade_an ss B hB hss e Γ s z c he
      simp only [rptAn,he,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simpa only [RptPoly.deg,Nat.max_zero,r15GradeE,r15GradeRank] using ih
  | .fork a b,Γ,st,sz,cs,h => by
    cases ha : rptAn ss Γ a with
    | none => simp [rptAn,ha] at h
    | some va =>
      obtain ⟨sa,za,ca⟩ := va
      cases hb : rptAn ss Γ b with
      | none => simp [rptAn,ha,hb] at h
      | some vb =>
        obtain ⟨sb,zb,cb⟩ := vb
        have ia := r15Grade_an ss B hB hss a Γ sa za ca ha
        have ib := r15Grade_an ss B hB hss b Γ sb zb cb hb
        have hh := r15Grade_fork hB a b
        simp only [rptAn,ha,hb,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        simp only [RptPoly.deg,Nat.max_zero]
        omega
  | .case e a b c,Γ,st,sz,cs,h => by
    cases he : rptAn ss Γ e with
    | none => simp [rptAn,he] at h
    | some ve =>
      obtain ⟨se,ze,ce⟩ := ve
      cases ha : rptAn ss Γ a with
      | none => simp [rptAn,he,ha] at h
      | some va =>
        obtain ⟨sa,za,ca⟩ := va
        have ie := r15Grade_an ss B hB hss e Γ se ze ce he
        have ia := r15Grade_an ss B hB hss a Γ sa za ca ha
        have hh := r15Grade_case hB e a b c
        have ho := r15Grade_one hB e
        by_cases hz : rptZero ce=true
        · cases hb : rptAn ss (.nrm::Γ) b with
          | none => simp [rptAn,he,ha,hz,hb] at h
          | some vb =>
            obtain ⟨sb,zb,cb⟩ := vb
            cases hc : rptAn ss (.nrm::.nrm::Γ) c with
            | none => simp [rptAn,he,ha,hz,hb,hc] at h
            | some vc =>
              obtain ⟨sc,zc,cc⟩ := vc
              cases ht : rptTl cb with
              | none => simp [rptAn,he,ha,hz,hb,hc,ht] at h
              | some cb' =>
                cases ht2 : rptTl2 cc with
                | none => simp [rptAn,he,ha,hz,hb,hc,ht,ht2] at h
                | some cc' =>
                  have ib := r15Grade_an ss B hB hss b (.nrm::Γ) sb zb cb hb
                  have ic := r15Grade_an ss B hB hss c (.nrm::.nrm::Γ) sc zc cc hc
                  have hn : max 1 ze.deg≤r15GradeE B e := by omega
                  have tb := Nat.le_trans (Nat.mul_le_mul ib.1 hn) hh.2.2.2.2.1
                  have tc := Nat.le_trans (Nat.mul_le_mul ic.1 hn) hh.2.2.2.2.2
                  have zb' := Nat.le_trans (Nat.mul_le_mul ib.2 hn) hh.2.2.2.2.1
                  have zc' := Nat.le_trans (Nat.mul_le_mul ic.2 hn) hh.2.2.2.2.2
                  simp only [rptAn,he,ha,hz,ite_true,hb,hc,ht,ht2,
                    Option.some.injEq,Prod.mk.injEq] at h
                  obtain ⟨rfl,rfl,rfl⟩ := h
                  simp only [RptPoly.deg,rpu14Degree_nb,Nat.max_zero]
                  omega
        · cases hb : rptAn ss (.sf::Γ) b with
          | none => simp [rptAn,he,ha,hz,hb] at h
          | some vb =>
            obtain ⟨sb,zb,cb⟩ := vb
            cases hc : rptAn ss (.sf::.sf::Γ) c with
            | none => simp [rptAn,he,ha,hz,hb,hc] at h
            | some vc =>
              obtain ⟨sc,zc,cc⟩ := vc
              have ib := r15Grade_an ss B hB hss b (.sf::Γ) sb zb cb hb
              have ic := r15Grade_an ss B hB hss c (.sf::.sf::Γ) sc zc cc hc
              have hm := rpu14Degree_mulC (rptM cb cc) ze
              simp only [rptAn,he,ha,hz,hb,hc] at h
              obtain ⟨rfl,rfl,rfl⟩ := h
              simp only [RptPoly.deg,Nat.max_zero]
              omega
  | .call f (.fork en es),Γ,st,sz,cs,h => by
    cases hf : ss[f]? with
    | none => simp [rptAn,hf] at h
    | some σ =>
      cases hn : rptAn ss Γ en with
      | none => simp [rptAn,hf,hn] at h
      | some vn =>
        obtain ⟨sn,zn,cn⟩ := vn
        cases hs : rptAn ss Γ es with
        | none => simp [rptAn,hf,hn,hs] at h
        | some vs =>
          obtain ⟨s,z,c⟩ := vs
          by_cases hz : rptZero cn=true
          · have hin := r15Grade_an ss B hB hss en Γ sn zn cn hn
            have his := r15Grade_an ss B hB hss es Γ s z c hs
            have hsig := hss f σ hf
            have hh := r15Grade_call hB f en es
            have ht := Nat.le_trans (Nat.mul_le_mul hsig.1 hin.2) hh.2.2
            have hsz := Nat.le_trans (Nat.mul_le_mul hsig.2 hin.2) hh.2.2
            have hm := rpu14Degree_mulC σ.c z
            simp only [rptAn,hf,hn,hs,hz,ite_true,Option.some.injEq,Prod.mk.injEq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            simp only [RptPoly.deg,Nat.max_zero]
            omega
          · simp [rptAn,hf,hn,hs,hz] at h
  | .call _ (.var _),_,_,_,_,h => by simp [rptAn] at h
  | .call _ .leaf,_,_,_,_,h => by simp [rptAn] at h
  | .call _ (.stem _),_,_,_,_,h => by simp [rptAn] at h
  | .call _ (.case _ _ _ _),_,_,_,_,h => by simp [rptAn] at h
  | .call _ (.call _ _),_,_,_,_,h => by simp [rptAn] at h

end Tree
end TreeCalculus

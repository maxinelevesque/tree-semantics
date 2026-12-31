/-
# Exact operational refinement of the addressed evaluator

Preparation, constructor dispatch and final recording are treated separately.
The semantic invariant retains the full expanded memo, store extension and the
actual dispatch-counter difference; ghost instrumentation is erased only by
primitive stability theorems. Literal branches precede memo consultation.

Not proved here. Resource polynomials and the same fixed-program separation
require the subsequent cost connection; output equality alone does not imply
either of them. All new proof source awaits an authorized remote check.
-/
import TreeCalculus.ReflHeap15Primitive

namespace TreeCalculus
namespace Tree

theorem r15HeapNotLiteral_iff (t : Tree) :
    isKLit t = false ↔ ∀ v, t ≠ .fork .leaf v := by
  cases t with
  | leaf => simp [isKLit]
  | stem t => simp [isKLit]
  | fork t s => cases t <;> simp [isKLit]

def r15HeapRequestSpec (H : r15HeapStore) (p : Pos) (M : Memo)
    (a b : Nat) (f x : Tree) : r15HeapRequest → Prop
  | .answer r => ∃ v, r15HeapExpand H r = some v ∧ EvalMS p M f x v 0 M
  | .dispatch ca cb => r15HeapLookup H a = some ca ∧ r15HeapLookup H b = some cb ∧
      Miss M.Has f x ∧ (p = .branch → isKLit f = false)

theorem r15HeapConsult_spec {S T : r15HeapMachine} {p : Pos} {M : Memo}
    {a b : Nat} {ca cb : r15HeapCell} {f x : Tree} {q : r15HeapRequest}
    (hS : r15HeapModel S M) (hf : r15HeapExpand S.store a = some f)
    (hx : r15HeapExpand S.store b = some x)
    (ha : r15HeapLookup S.store a = some ca) (hb : r15HeapLookup S.store b = some cb)
    (hp : p = .branch → isKLit f = false)
    (h : r15HeapConsultM a b ca cb S = some (q, T)) :
    r15HeapStable S T ∧ r15HeapRequestSpec S.store p M a b f x q := by
  simp only [r15HeapConsultM, r15HeapBind_iff] at h
  obtain ⟨hit, U, hm, h⟩ := h
  obtain ⟨hread, hstable⟩ := r15HeapMemoM_spec hm
  cases hit with
  | none =>
    have he := (r15HeapPure_iff _ _ _ _).1 h
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hstable, ha, hb,
      (r15HeapMemoRead_miss_iff hS.2.1 hS.2.2.1 hf hx).1 hread, hp⟩
  | some r =>
    have he := (r15HeapPure_iff _ _ _ _).1 h
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨g, y, v, hg, hy, hv, hmem⟩ :=
      r15HeapMemoExpand_row hS.2.2.1 (r15HeapMemoRead_sound hread)
    have ef := Option.some.inj (hf.symm.trans hg)
    have ex := Option.some.inj (hx.symm.trans hy)
    subst g; subst y
    exact ⟨hstable, v, hv, .hit hp hmem⟩

theorem r15HeapPrepare_spec {S T : r15HeapMachine} {p : Pos} {M : Memo}
    {a b : Nat} {f x : Tree} {q : r15HeapRequest}
    (hS : r15HeapModel S M) (hf : r15HeapExpand S.store a = some f)
    (hx : r15HeapExpand S.store b = some x)
    (h : r15HeapPrepareM p a b S = some (q, T)) :
    r15HeapStable S T ∧ r15HeapRequestSpec S.store p M a b f x q := by
  simp only [r15HeapPrepareM, r15HeapBind_iff] at h
  obtain ⟨pu, S0, hpush, ca, S1, hreadA, cb, S2, hreadB, lit, S3, hklit, h⟩ := h
  have hs0 := r15HeapPush_spec hpush
  obtain ⟨hca, hs1⟩ := r15HeapReadM_spec hreadA
  obtain ⟨hcb, hs2⟩ := r15HeapReadM_spec hreadB
  obtain ⟨hkl, hs3⟩ := r15HeapKRootM_spec hklit
  have hs01 := r15HeapStable_trans hs0 hs1
  have hs02 := r15HeapStable_trans hs01 hs2
  have hs03 := r15HeapStable_trans hs02 hs3
  have hModel := r15HeapStable_model hs03 hS
  have hfa : r15HeapExpand S3.store a = some f := by simpa only [hs03.1] using hf
  have hxb : r15HeapExpand S3.store b = some x := by simpa only [hs03.1] using hx
  have hca' : r15HeapLookup S3.store a = some ca := by simpa only [hs03.1, hs0.1] using hca
  have hcb' : r15HeapLookup S3.store b = some cb := by simpa only [hs03.1, hs01.1] using hcb
  have hkl' : r15HeapKRoot S3.store a = some lit := by
    simpa only [hs03.1, hs02.1] using hkl
  have hfinish (hp : p = .branch → isKLit f = false)
      (hc : r15HeapConsultM a b ca cb S3 = some (q, T)) :
      r15HeapStable S T ∧ r15HeapRequestSpec S.store p M a b f x q := by
    obtain ⟨hst, hspec⟩ := r15HeapConsult_spec hModel hfa hxb hca' hcb' hp hc
    exact ⟨r15HeapStable_trans hs03 hst, by simpa only [hs03.1] using hspec⟩
  cases p with
  | app =>
    cases lit <;> exact hfinish (fun e => nomatch e) h
  | branch =>
    cases lit with
    | none =>
      have hp : isKLit f = false := (r15HeapNotLiteral_iff f).2
        ((r15HeapKRoot_none_iff hModel.1 hfa).1 hkl')
      exact hfinish (fun _ => hp) h
    | some r =>
      have he := (r15HeapPure_iff _ _ _ _).1 h
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨v, hv, hr⟩ := r15HeapKRoot_some_sound hModel.1 hkl'
      have ef := Option.some.inj (hfa.symm.trans hv)
      subst f
      exact ⟨hs03, v, by simpa only [hs03.1] using hr, .lit⟩

def r15HeapEvalPost (p : Pos) (S T : r15HeapMachine) (M : Memo)
    (f z : Tree) (r : Nat) : Prop :=
  ∃ v n N, EvalMS p M f z v n N ∧ r15HeapModel T N ∧
    r15HeapExpand T.store r = some v ∧ r15HeapExtends S.store T.store ∧
    T.dispatches = S.dispatches + n

def r15HeapGoCorrect
    (go : Pos → Nat → Nat → r15HeapM Nat) : Prop :=
  ∀ p S T M a b r f z, r15HeapModel S M →
    r15HeapExpand S.store a = some f → r15HeapExpand S.store b = some z →
    go p a b S = some (r, T) → r15HeapEvalPost p S T M f z r

/-- The current application has not yet been recorded. Only its recursive
subapplications have changed the dispatch counter and memo. -/
def r15HeapBodyPost (p : Pos) (S T : r15HeapMachine) (M : Memo)
    (f z : Tree) (r d : Nat) : Prop :=
  ∃ v n N, EvalMS p M f z v (n + d) ((f, z, v) :: N) ∧ r15HeapModel T N ∧
    r15HeapExpand T.store r = some v ∧ r15HeapExtends S.store T.store ∧
    T.dispatches = S.dispatches + n

theorem r15HeapBodyPost_stable {p : Pos} {S T U : r15HeapMachine} {M : Memo}
    {f z : Tree} {r d : Nat} (h : r15HeapBodyPost p S T M f z r d)
    (hs : r15HeapStable T U) : r15HeapBodyPost p S U M f z r d := by
  obtain ⟨v, n, N, he, hm, hv, hx, hc⟩ := h
  exact ⟨v, n, N, he, r15HeapStable_model hs hm,
    r15HeapExtends_value (r15HeapStable_extends hs) hv,
    r15HeapExtends_trans hx (r15HeapStable_extends hs), hs.2.2.trans hc⟩

theorem r15HeapBody_correct
    (go : Pos → Nat → Nat → r15HeapM Nat) (hgo : r15HeapGoCorrect go)
    {S T : r15HeapMachine} {p : Pos} {M : Memo} {a b r d : Nat}
    {ca cb : r15HeapCell} {f z : Tree} (hS : r15HeapModel S M)
    (hf : r15HeapExpand S.store a = some f) (hz : r15HeapExpand S.store b = some z)
    (hca : r15HeapLookup S.store a = some ca) (hcb : r15HeapLookup S.store b = some cb)
    (hmiss : Miss M.Has f z) (hp : p = .branch → isKLit f = false)
    (h : r15HeapBodyM go ca cb b S = some ((r, d), T)) :
    r15HeapBodyPost p S T M f z r d := by
  cases ca with
  | leaf =>
    have ef := Option.some.inj (hf.symm.trans ((r15HeapRead_leaf_iff hS.1 a).1 hca))
    subst f
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hm, he, hv, hc⟩ := r15HeapInternM_model hS hi
    exact ⟨.stem z, 0, M, .leaf hmiss, hm,
      by simpa [r15HeapCell_value, hz] using hv, he, by simpa using hc⟩
  | stem u =>
    obtain ⟨x, hu, hf'⟩ := r15HeapLookup_stem_values hS.1 hca
    have ef := Option.some.inj (hf.symm.trans hf')
    subst f
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hm, he, hv, hc⟩ := r15HeapInternM_model hS hi
    exact ⟨.fork x z, 0, M, .stem hmiss, hm,
      by simpa [r15HeapCell_value, hu, hz] using hv, he, by simpa using hc⟩
  | fork u v =>
    obtain ⟨g, y, hu, hv, hf'⟩ := r15HeapLookup_fork_values hS.1 hca
    have ef := Option.some.inj (hf.symm.trans hf')
    subst f
    simp only [r15HeapBodyM, r15HeapBind_iff] at h
    obtain ⟨cu, U, hread, h⟩ := h
    obtain ⟨hcu, hstable⟩ := r15HeapReadM_spec hread
    have hU := r15HeapStable_model hstable hS
    have hSU := r15HeapStable_extends hstable
    cases cu with
    | leaf =>
      have eg := Option.some.inj (hu.symm.trans ((r15HeapRead_leaf_iff hS.1 u).1 hcu))
      subst g
      have he := (r15HeapPure_iff _ _ _ _).1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      cases p with
      | branch => have hn := hp rfl; simp [isKLit] at hn
      | app =>
        exact ⟨y, 0, M, .k hmiss, hU, r15HeapExtends_value hSU hv, hSU,
          by simpa using hstable.2.2⟩
    | stem w =>
      obtain ⟨x, hw, hu'⟩ := r15HeapLookup_stem_values hS.1 hcu
      have eg := Option.some.inj (hu.symm.trans hu')
      subst g
      simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
      obtain ⟨xz, A, h1, unit1, B, hhold, rr, C, hcombine,
        unit2, D, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨xzv, n1, M1, he1, hA, hxz, hUA, hc1⟩ := hgo .branch U A M w b xz x z
        hU (r15HeapExtends_value hSU hw) (r15HeapExtends_value hSU hz) h1
      have hab := r15HeapHold_spec hhold
      have hB := r15HeapStable_model hab hA
      have hSB := r15HeapExtends_trans (r15HeapExtends_trans hSU hUA) (r15HeapStable_extends hab)
      have hxzB := r15HeapExtends_value (r15HeapStable_extends hab) hxz
      simp only [r15HeapSCombineM, r15HeapBind_iff] at hcombine
      obtain ⟨klit, K, hklit, hcombine⟩ := hcombine
      obtain ⟨hk, hbk⟩ := r15HeapKRootM_spec hklit
      have hK := r15HeapStable_model hbk hB
      have hSK := r15HeapExtends_trans hSB (r15HeapStable_extends hbk)
      have hxzK := r15HeapExtends_value (r15HeapStable_extends hbk) hxzB
      have hpost : r15HeapBodyPost p S C M (.fork (.stem x) y) z rr 1 := by
        cases klit with
        | some q =>
          have he := (r15HeapPure_iff _ _ _ _).1 hcombine
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨rv, hLit, hq⟩ := r15HeapKRoot_some_sound hB.1 hk
          have eLit := Option.some.inj (hxzB.symm.trans hLit)
          subst xzv
          refine ⟨rv, n1, M1, .sk hmiss he1, hK,
            r15HeapExtends_value (r15HeapStable_extends hbk) hq, hSK, ?_⟩
          have h0 := hstable.2.2
          have h1 := hab.2.2
          have h2 := hbk.2.2
          omega
        | none =>
          have hn := (r15HeapKRoot_none_iff hB.1 hxzB).1 hk
          simp only [r15HeapBind_iff, r15HeapPure_iff] at hcombine
          obtain ⟨yz, A2, h2, holdUnit, B2, hhold2, r3, A3, h3,
            dropUnit, B3, hdrop2, rfl, rfl⟩ := hcombine
          obtain ⟨yzv, n2, M2, he2, hA2, hyz, hKA2, hc2⟩ := hgo .branch K A2 M1 v b yz y z
            hK (r15HeapExtends_value hSK hv) (r15HeapExtends_value hSK hz) h2
          have hab2 := r15HeapHold_spec hhold2
          have hB2 := r15HeapStable_model hab2 hA2
          have hKB2 := r15HeapExtends_trans hKA2 (r15HeapStable_extends hab2)
          obtain ⟨rv, n3, M3, he3, hA3, hr3, hB2A3, hc3⟩ := hgo .app B2 A3 M2 xz yz r3 xzv yzv
            hB2 (r15HeapExtends_value hKB2 hxzK)
            (r15HeapExtends_value (r15HeapStable_extends hab2) hyz) h3
          have hab3 := r15HeapDrop_spec hdrop2
          have hSC := r15HeapExtends_trans hSK
            (r15HeapExtends_trans hKB2 (r15HeapExtends_trans hB2A3 (r15HeapStable_extends hab3)))
          refine ⟨rv, n1 + n2 + n3, M3, .s hmiss he1 hn he2 he3,
            r15HeapStable_model hab3 hA3,
            r15HeapExtends_value (r15HeapStable_extends hab3) hr3, hSC, ?_⟩
          have h0 := hstable.2.2
          have hh1 := hab.2.2
          have hh2 := hbk.2.2
          have hh3 := hab2.2.2
          have hh4 := hab3.2.2
          omega
      exact r15HeapBodyPost_stable hpost (r15HeapDrop_spec hdrop)
    | fork w xx =>
      obtain ⟨wv, xv, hw, hxx, hu'⟩ := r15HeapLookup_fork_values hS.1 hcu
      have eg := Option.some.inj (hu.symm.trans hu')
      subst g
      cases cb with
      | leaf =>
        have ez := Option.some.inj (hz.symm.trans ((r15HeapRead_leaf_iff hS.1 b).1 hcb))
        subst z
        have he := (r15HeapPure_iff _ _ _ _).1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact ⟨wv, 0, M, .tleaf hmiss, hU, r15HeapExtends_value hSU hw,
          hSU, by simpa using hstable.2.2⟩
      | stem zz =>
        obtain ⟨zv, hzz, hz'⟩ := r15HeapLookup_stem_values hS.1 hcb
        have ez := Option.some.inj (hz.symm.trans hz')
        subst z
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨rr, A, h1, ⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨rv, n1, M1, he1, hA, hr, hUA, hc1⟩ := hgo .app U A M xx zz rr xv zv
          hU (r15HeapExtends_value hSU hxx) (r15HeapExtends_value hSU hzz) h1
        exact ⟨rv, n1, M1, .tstem hmiss he1, hA, hr,
          r15HeapExtends_trans hSU hUA, by have := hstable.2.2; omega⟩
      | fork zz tt =>
        obtain ⟨zv, tv, hzz, htt, hz'⟩ := r15HeapLookup_fork_values hS.1 hcb
        have ez := Option.some.inj (hz.symm.trans hz')
        subst z
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨yz, A1, h1, holdUnit, B1, hhold, rr, A2, h2,
          dropUnit, B2, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨yzv, n1, M1, he1, hA1, hyz, hUA1, hc1⟩ := hgo .app U A1 M v zz yz y zv
          hU (r15HeapExtends_value hSU hv) (r15HeapExtends_value hSU hzz) h1
        have hab := r15HeapHold_spec hhold
        have hB1 := r15HeapStable_model hab hA1
        have hSB1 := r15HeapExtends_trans (r15HeapExtends_trans hSU hUA1) (r15HeapStable_extends hab)
        obtain ⟨rv, n2, M2, he2, hA2, hr, hB1A2, hc2⟩ := hgo .app B1 A2 M1 yz tt rr yzv tv
          hB1 (r15HeapExtends_value (r15HeapStable_extends hab) hyz)
          (r15HeapExtends_value hSB1 htt) h2
        have hab2 := r15HeapDrop_spec hdrop
        refine ⟨rv, n1 + n2, M2, .tfork hmiss he1 he2,
          r15HeapStable_model hab2 hA2,
          r15HeapExtends_value (r15HeapStable_extends hab2) hr,
          r15HeapExtends_trans hSB1 (r15HeapExtends_trans hB1A2 (r15HeapStable_extends hab2)), ?_⟩
        have h0 := hstable.2.2
        have h1 := hab.2.2
        have h2 := hab2.2.2
        omega

/-- Joint exact forward simulation for every fuel and every correct initial
memo, including additional correct rows and duplicate rows. The complete final
memo and counter difference are retained, not merely the final EvalD value. -/
theorem r15HeapEval_correct (fuel : Nat) : r15HeapGoCorrect (r15HeapEval fuel) := by
  induction fuel with
  | zero =>
    intro p S T M a b r f z hS hf hz h
    cases h
  | succ fuel ih =>
    intro p S T M a b r f z hS hf hz h
    simp only [r15HeapEval, r15HeapBind_iff] at h
    obtain ⟨q, U, hprep, h⟩ := h
    obtain ⟨hsu, hq⟩ := r15HeapPrepare_spec hS hf hz hprep
    have hU := r15HeapStable_model hsu hS
    have hSU := r15HeapStable_extends hsu
    cases q with
    | answer rr =>
      obtain ⟨v, hv, he⟩ := hq
      obtain ⟨er, hut⟩ := r15HeapReturn_spec h
      subst r
      have hst := r15HeapStable_trans hsu hut
      exact ⟨v, 0, M, he, r15HeapStable_model hst hS,
        r15HeapExtends_value (r15HeapStable_extends hst) hv,
        r15HeapStable_extends hst, by simpa using hst.2.2⟩
    | dispatch ca cb =>
      obtain ⟨ha, hb, hmiss, hp⟩ := hq
      simp only [r15HeapBind_iff] at h
      obtain ⟨⟨rr, d⟩, V, hbody, recordUnit, W, hrecord, hreturn⟩ := h
      obtain ⟨v, n, N, heval, hV, hv, hUV, hcounter⟩ := r15HeapBody_correct
        (r15HeapEval fuel) ih hU (r15HeapExtends_value hSU hf) (r15HeapExtends_value hSU hz)
        (by simpa only [hsu.1] using ha) (by simpa only [hsu.1] using hb) hmiss hp hbody
      have hSV := r15HeapExtends_trans hSU hUV
      have hd := (heval.evalD hS.2.2.2).1
      obtain ⟨hW, hstoreW, hcounterW⟩ := r15HeapRecord_spec hV
        (r15HeapExtends_value hSV hf) (r15HeapExtends_value hSV hz) hv hd hrecord
      obtain ⟨er, hwt⟩ := r15HeapReturn_spec hreturn
      subst r
      have hVW : r15HeapExtends V.store W.store := by
        rw [hstoreW]
        exact r15HeapExtends_refl _
      have hVT := r15HeapExtends_trans hVW (r15HeapStable_extends hwt)
      refine ⟨v, n + d, (f, z, v) :: N, heval, r15HeapStable_model hwt hW,
        r15HeapExtends_value hVT hv, r15HeapExtends_trans hSV hVT, ?_⟩
      have h0 := hsu.2.2
      have h1 := hwt.2.2
      omega

theorem r15HeapRun_refines {fuel : Nat} {p : Pos} {S T : r15HeapMachine}
    {a b r : Nat} {f z : Tree} {M : Memo}
    (hS : r15HeapModel S M) (hf : r15HeapExpand S.store a = some f)
    (hz : r15HeapExpand S.store b = some z) (h : r15HeapRun fuel p S a b r T) :
    ∃ v n N, EvalMS p M f z v n N ∧
      r15HeapExpand T.store r = some v ∧ r15HeapMemoExpand T.store T.memo = some N ∧
      T.dispatches = S.dispatches + n ∧ r15HeapOK T.store ∧
      r15HeapCanonical T.store ∧ r15HeapExtends S.store T.store := by
  obtain ⟨v, n, N, he, hm, hv, hx, hc⟩ :=
    r15HeapEval_correct fuel p S T M a b r f z hS hf hz h
  exact ⟨v, n, N, he, hv, hm.2.2.1, hc, hm.1, hm.2.1, hx⟩

end Tree
end TreeCalculus

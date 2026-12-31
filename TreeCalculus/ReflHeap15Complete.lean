/-
# Sufficient fuel and exact converse for addressed execution

Fuel counts recursive depth. Every recursive `EvalMS` constructor adds one
charged dispatch, so a child count is strictly below its parent's count.
Consequently the candidate `n < fuel` is sufficient; no expanded-tree depth
or code-size estimate is required for the recursive evaluator itself.

Not proved here. Input conversion, primitive operation charges and graph
delivery must still be composed into the concrete polynomial and peak bounds.
-/
import TreeCalculus.ReflHeap15Refine

namespace TreeCalculus
namespace Tree

theorem r15HeapHold_exists (S : r15HeapMachine) (a : Nat) :
    ∃ T, r15HeapHoldM a S = some ((), T) := ⟨_, rfl⟩

theorem r15HeapDrop_exists (S : r15HeapMachine) (a : Nat) :
    ∃ T, r15HeapDropM a S = some ((), T) := ⟨_, rfl⟩

theorem r15HeapPush_exists (S : r15HeapMachine) (a b : Nat) :
    ∃ T, r15HeapPushM a b S = some ((), T) := ⟨_, rfl⟩

theorem r15HeapConsult_exists (S : r15HeapMachine) (a b : Nat) (ca cb : r15HeapCell) :
    ∃ q T, r15HeapConsultM a b ca cb S = some (q, T) := by
  let U := r15HeapCharge S
    { steps := (r15HeapMemoRead S.memo ⟨a, b⟩).2,
      workspace := r15HeapKey_words ⟨a, b⟩ + 2 }
  have hm : r15HeapMemoM ⟨a, b⟩ S =
      some ((r15HeapMemoRead S.memo ⟨a, b⟩).1, U) := rfl
  cases h : (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
  | none =>
    refine ⟨.dispatch ca cb, U, ?_⟩
    unfold r15HeapConsultM
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨none, U, ?_, ?_⟩
    · simpa only [h] using hm
    · rfl
  | some r =>
    refine ⟨.answer r, U, ?_⟩
    unfold r15HeapConsultM
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨some r, U, ?_, ?_⟩
    · simpa only [h] using hm
    · rfl

theorem r15HeapPrepare_exists {S : r15HeapMachine} {p : Pos} {a b : Nat}
    {M : Memo} {f z : Tree} (hS : r15HeapModel S M)
    (hf : r15HeapExpand S.store a = some f) (hz : r15HeapExpand S.store b = some z) :
    ∃ q T, r15HeapPrepareM p a b S = some (q, T) := by
  obtain ⟨S0, hpush⟩ := r15HeapPush_exists S a b
  have hs0 := r15HeapPush_spec hpush
  have hm0 := r15HeapStable_model hs0 hS
  obtain ⟨ca, ha, _⟩ := r15HeapRead_cell hm0.1
    (r15HeapExtends_value (r15HeapStable_extends hs0) hf)
  obtain ⟨S1, hreadA⟩ := r15HeapReadM_exists ha
  have hs1 := (r15HeapReadM_spec hreadA).2
  have hs01 := r15HeapStable_trans hs0 hs1
  have hm1 := r15HeapStable_model hs01 hS
  obtain ⟨cb, hb, _⟩ := r15HeapRead_cell hm1.1
    (r15HeapExtends_value (r15HeapStable_extends hs01) hz)
  obtain ⟨S2, hreadB⟩ := r15HeapReadM_exists hb
  have hs2 := (r15HeapReadM_spec hreadB).2
  have hs02 := r15HeapStable_trans hs01 hs2
  have hm2 := r15HeapStable_model hs02 hS
  obtain ⟨lit, hlit⟩ := r15HeapKRoot_total hm2.1
    (r15HeapExtends_value (r15HeapStable_extends hs02) hf)
  obtain ⟨S3, hK⟩ := r15HeapKRootM_exists hlit
  obtain ⟨q, S4, hconsult⟩ := r15HeapConsult_exists S3 a b ca cb
  have hprefix (q' : r15HeapRequest) (T : r15HeapMachine)
      (hfinal : (match p, lit with
        | .branch, some v => (pure (.answer v) : r15HeapM r15HeapRequest)
        | _, _ => r15HeapConsultM a b ca cb) S3 = some (q', T)) :
      r15HeapPrepareM p a b S = some (q', T) := by
    unfold r15HeapPrepareM
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨(), S0, hpush, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨ca, S1, hreadA, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨cb, S2, hreadB, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    exact ⟨lit, S3, hK, hfinal⟩
  cases p with
  | app =>
    refine ⟨q, S4, hprefix q S4 ?_⟩
    cases lit <;> exact hconsult
  | branch =>
    cases lit with
    | none => exact ⟨q, S4, hprefix q S4 hconsult⟩
    | some v => exact ⟨.answer v, S3, hprefix (.answer v) S3 rfl⟩

theorem r15HeapEval_answer_exists {fuel : Nat} {p : Pos} {S U : r15HeapMachine}
    {a b r : Nat} (h : r15HeapPrepareM p a b S = some (.answer r, U)) :
    ∃ T, r15HeapEval (fuel + 1) p a b S = some (r, T) := by
  let T := r15HeapCharge U
    { steps := r15HeapFrame_words a b + r + 1, released := r15HeapFrame_words a b }
  refine ⟨T, (r15HeapFixture_answer_eq (fuel := fuel) h).trans ?_⟩
  rfl

theorem r15HeapEval_dispatch_exists {fuel : Nat} {p : Pos} {S U V : r15HeapMachine}
    {a b r d : Nat} {ca cb : r15HeapCell}
    (hp : r15HeapPrepareM p a b S = some (.dispatch ca cb, U))
    (hb : r15HeapBodyM (r15HeapEval fuel) ca cb b U = some ((r, d), V)) :
    ∃ T, r15HeapEval (fuel + 1) p a b S = some (r, T) := by
  let words := r15HeapKey_words ⟨a, b⟩ + r + 2
  let W := r15HeapCharge
    { V with memo := (⟨a, b⟩, r) :: V.memo, dispatches := V.dispatches + d }
    { steps := words + d, allocated := words, retained := words, workspace := words + 2 }
  let T := r15HeapCharge W
    { steps := r15HeapFrame_words a b + r + 1, released := r15HeapFrame_words a b }
  refine ⟨T, (r15HeapFixture_dispatch_eq (fuel := fuel) hp hb).trans ?_⟩
  apply (r15HeapBind_iff _ _ _ _ _).2
  exact ⟨(), W, rfl, rfl⟩

/-- A supplied abstract run is used as a proof for totality, never as runtime
data. Determinism then identifies the complete memo and exact count of the
constructed concrete run with that same abstract derivation. -/
theorem r15HeapEval_align {fuel : Nat} {p : Pos} {S T : r15HeapMachine}
    {M N : Memo} {f z v : Tree} {n a b r : Nat}
    (hS : r15HeapModel S M) (hf : r15HeapExpand S.store a = some f)
    (hz : r15HeapExpand S.store b = some z) (he : EvalMS p M f z v n N)
    (h : r15HeapEval fuel p a b S = some (r, T)) :
    r15HeapModel T N ∧ r15HeapExpand T.store r = some v ∧
      r15HeapExtends S.store T.store ∧ T.dispatches = S.dispatches + n := by
  obtain ⟨w, k, L, he', hm, hv, hx, hc⟩ :=
    r15HeapEval_correct fuel p S T M a b r f z hS hf hz h
  obtain ⟨ev, en, eN⟩ := EvalMS.det hS.2.2.2 he he'
  subst w; subst k; subst L
  exact ⟨hm, hv, hx, hc⟩

def r15HeapGoComplete (go : Pos → Nat → Nat → r15HeapM Nat) (fuel : Nat) : Prop :=
  ∀ p S M N f z v n a b, EvalMS p M f z v n N → n < fuel →
    r15HeapModel S M → r15HeapExpand S.store a = some f →
    r15HeapExpand S.store b = some z →
    ∃ r T, go p a b S = some (r, T) ∧ r15HeapModel T N ∧
      r15HeapExpand T.store r = some v ∧ r15HeapExtends S.store T.store ∧
      T.dispatches = S.dispatches + n

theorem r15HeapBody_complete (go : Pos → Nat → Nat → r15HeapM Nat) (fuel : Nat)
    (hgo : r15HeapGoComplete go fuel) {p : Pos} {S : r15HeapMachine}
    {M N : Memo} {f z rv : Tree} {n a b : Nat} {ca cb : r15HeapCell}
    (he : EvalMS p M f z rv n N) (hn : n ≤ fuel) (hS : r15HeapModel S M)
    (hf : r15HeapExpand S.store a = some f) (hz : r15HeapExpand S.store b = some z)
    (hca : r15HeapLookup S.store a = some ca) (hcb : r15HeapLookup S.store b = some cb)
    (hmiss : Miss M.Has f z) (hp : p = .branch → isKLit f = false) :
    ∃ r d T, r15HeapBodyM go ca cb b S = some ((r, d), T) := by
  have map_some {α β : Type} (g : α → β) (m : r15HeapM α)
      {A B : r15HeapMachine} {x : α} (hm : m A = some (x, B)) :
      (g <$> m) A = some (g x, B) := by
    change (m A).bind (fun q => some (g q.1, q.2)) = some (g x, B)
    simpa only [hm, Option.bind_some]
  cases he with
  | lit => have hc := hp rfl; simp [isKLit] at hc
  | hit _ hm => exact (hmiss _ hm).elim
  | leaf _ =>
    have hleaf := (r15HeapRead_leaf_iff hS.1 a).2 hf
    have ec := Option.some.inj (hca.symm.trans hleaf)
    subst ca
    obtain ⟨r, T, hi⟩ := r15HeapInternM_exists S (.stem b)
      (by simpa [r15HeapCell_valid] using r15HeapExpand_address hz)
    refine ⟨r, 0, T, ?_⟩
    change ((fun root : Nat => (root, 0)) <$> r15HeapInternM (.stem b)) S = _
    exact map_some (fun root => (root, 0)) (r15HeapInternM (.stem b)) hi
  | @stem p M u z _ =>
    obtain ⟨uu, hc, hu⟩ := (r15HeapRead_stem_iff hS.1 a u).1 hf
    have ec := Option.some.inj (hca.symm.trans hc)
    subst ca
    obtain ⟨r, T, hi⟩ := r15HeapInternM_exists S (.fork uu b)
      (by simp [r15HeapCell_valid, r15HeapExpand_address hu, r15HeapExpand_address hz])
    refine ⟨r, 0, T, ?_⟩
    change ((fun root : Nat => (root, 0)) <$> r15HeapInternM (.fork uu b)) S = _
    exact map_some (fun root => (root, 0)) (r15HeapInternM (.fork uu b)) hi
  | @k M y z _ =>
    obtain ⟨uu, vv, hc, hu, hv⟩ := (r15HeapRead_fork_iff hS.1 a .leaf rv).1 hf
    have ec := Option.some.inj (hca.symm.trans hc)
    subst ca
    obtain ⟨U, hread⟩ := r15HeapReadM_exists ((r15HeapRead_leaf_iff hS.1 uu).2 hu)
    refine ⟨vv, 1, U, ?_⟩
    unfold r15HeapBodyM
    apply (r15HeapBind_iff _ _ _ _ _).2
    exact ⟨.leaf, U, hread, rfl⟩
  | @sk p M M1 x y z w n _ he1 =>
    obtain ⟨uu, yy, hc, hu, hy⟩ := (r15HeapRead_fork_iff hS.1 a (.stem x) y).1 hf
    obtain ⟨xx, hcu, hxx⟩ := (r15HeapRead_stem_iff hS.1 uu x).1 hu
    have ec := Option.some.inj (hca.symm.trans hc)
    subst ca
    obtain ⟨U, hread⟩ := r15HeapReadM_exists hcu
    have hsu := (r15HeapReadM_spec hread).2
    have hSU := r15HeapStable_extends hsu
    obtain ⟨xz, A, h1, hA, hxz, hUA, _⟩ := hgo .branch U M M1 x z (.fork .leaf rv) n xx b
      he1 (by omega) (r15HeapStable_model hsu hS)
      (r15HeapExtends_value hSU hxx) (r15HeapExtends_value hSU hz)
    obtain ⟨B, hhold⟩ := r15HeapHold_exists A xz
    have hab := r15HeapHold_spec hhold
    have hB := r15HeapStable_model hab hA
    have hxzB := r15HeapExtends_value (r15HeapStable_extends hab) hxz
    obtain ⟨ll, ww, _, _, hww⟩ := (r15HeapRead_fork_iff hB.1 xz .leaf rv).1 hxzB
    have hk : r15HeapKRoot B.store xz = some (some ww) :=
      (r15HeapKRoot_some_iff hB.1 hB.2.1 hxzB).2 ⟨rv, rfl, hww⟩
    obtain ⟨K, hK⟩ := r15HeapKRootM_exists hk
    have hcombine : r15HeapSCombineM go xz yy b B = some (ww, K) := by
      unfold r15HeapSCombineM
      apply (r15HeapBind_iff _ _ _ _ _).2
      exact ⟨some ww, K, hK, rfl⟩
    obtain ⟨D, hdrop⟩ := r15HeapDrop_exists K xz
    refine ⟨ww, 1, D, ?_⟩
    unfold r15HeapBodyM
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨.stem xx, U, hread, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨xz, A, h1, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨(), B, hhold, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨ww, K, hcombine, ?_⟩
    exact map_some (fun _ : Unit => (ww, 1)) (r15HeapDropM xz) hdrop
  | @s p M M1 M2 M3 x y z xzv yzv result n1 n2 n3 _ he1 hne he2 he3 =>
    obtain ⟨uu, yy, hc, hu, hy⟩ := (r15HeapRead_fork_iff hS.1 a (.stem x) y).1 hf
    obtain ⟨xx, hcu, hxx⟩ := (r15HeapRead_stem_iff hS.1 uu x).1 hu
    have ec := Option.some.inj (hca.symm.trans hc)
    subst ca
    obtain ⟨U, hread⟩ := r15HeapReadM_exists hcu
    have hsu := (r15HeapReadM_spec hread).2
    have hSU := r15HeapStable_extends hsu
    obtain ⟨xz, A, h1, hA, hxz, hUA, _⟩ := hgo .branch U M M1 x z xzv n1 xx b
      he1 (by omega) (r15HeapStable_model hsu hS)
      (r15HeapExtends_value hSU hxx) (r15HeapExtends_value hSU hz)
    obtain ⟨B, hhold⟩ := r15HeapHold_exists A xz
    have hab := r15HeapHold_spec hhold
    have hB := r15HeapStable_model hab hA
    have hxzB := r15HeapExtends_value (r15HeapStable_extends hab) hxz
    have hk := (r15HeapKRoot_none_iff hB.1 hxzB).2 hne
    obtain ⟨K, hK⟩ := r15HeapKRootM_exists hk
    have hbk := (r15HeapKRootM_spec hK).2
    have hKmodel := r15HeapStable_model hbk hB
    have hSK := r15HeapExtends_trans (r15HeapExtends_trans hSU hUA)
      (r15HeapExtends_trans (r15HeapStable_extends hab) (r15HeapStable_extends hbk))
    obtain ⟨yz, A2, h2, hA2, hyz, hKA2, _⟩ := hgo .branch K M1 M2 y z yzv n2 yy b
      he2 (by omega) hKmodel (r15HeapExtends_value hSK hy) (r15HeapExtends_value hSK hz)
    obtain ⟨B2, hhold2⟩ := r15HeapHold_exists A2 yz
    have hab2 := r15HeapHold_spec hhold2
    have hB2 := r15HeapStable_model hab2 hA2
    have hKB2 := r15HeapExtends_trans hKA2 (r15HeapStable_extends hab2)
    have hxzK := r15HeapExtends_value (r15HeapStable_extends hbk) hxzB
    obtain ⟨r, A3, h3, hA3, hr, hB2A3, _⟩ := hgo .app B2 M2 M3 xzv yzv rv n3 xz yz
      he3 (by omega) hB2 (r15HeapExtends_value hKB2 hxzK)
      (r15HeapExtends_value (r15HeapStable_extends hab2) hyz)
    obtain ⟨B3, hdrop2⟩ := r15HeapDrop_exists A3 yz
    have hcombine : r15HeapSCombineM go xz yy b B = some (r, B3) := by
      unfold r15HeapSCombineM
      apply (r15HeapBind_iff _ _ _ _ _).2
      refine ⟨none, K, hK, ?_⟩
      apply (r15HeapBind_iff _ _ _ _ _).2
      refine ⟨yz, A2, h2, ?_⟩
      apply (r15HeapBind_iff _ _ _ _ _).2
      refine ⟨(), B2, hhold2, ?_⟩
      apply (r15HeapBind_iff _ _ _ _ _).2
      refine ⟨r, A3, h3, ?_⟩
      exact map_some (fun _ : Unit => r) (r15HeapDropM yz) hdrop2
    obtain ⟨D, hdrop⟩ := r15HeapDrop_exists B3 xz
    refine ⟨r, 1, D, ?_⟩
    unfold r15HeapBodyM
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨.stem xx, U, hread, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨xz, A, h1, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨(), B, hhold, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨r, B3, hcombine, ?_⟩
    exact map_some (fun _ : Unit => (r, 1)) (r15HeapDropM xz) hdrop
  | @tleaf p M w x y _ =>
    obtain ⟨uu, yy, hc, hu, hy⟩ := (r15HeapRead_fork_iff hS.1 a (.fork rv x) y).1 hf
    obtain ⟨ww, xx, hcu, hw, hx⟩ := (r15HeapRead_fork_iff hS.1 uu rv x).1 hu
    have ec := Option.some.inj (hca.symm.trans hc)
    subst ca
    have eb := Option.some.inj (hcb.symm.trans ((r15HeapRead_leaf_iff hS.1 b).2 hz))
    subst cb
    obtain ⟨U, hread⟩ := r15HeapReadM_exists hcu
    refine ⟨ww, 1, U, ?_⟩
    unfold r15HeapBodyM
    apply (r15HeapBind_iff _ _ _ _ _).2
    exact ⟨.fork ww xx, U, hread, rfl⟩
  | @tstem p M M1 w x y z result n _ he1 =>
    obtain ⟨uu, yy, hc, hu, hy⟩ := (r15HeapRead_fork_iff hS.1 a (.fork w x) y).1 hf
    obtain ⟨ww, xx, hcu, hw, hx⟩ := (r15HeapRead_fork_iff hS.1 uu w x).1 hu
    obtain ⟨zz, hcz, hzz⟩ := (r15HeapRead_stem_iff hS.1 b z).1 hz
    have ec := Option.some.inj (hca.symm.trans hc)
    subst ca
    have eb := Option.some.inj (hcb.symm.trans hcz)
    subst cb
    obtain ⟨U, hread⟩ := r15HeapReadM_exists hcu
    have hsu := (r15HeapReadM_spec hread).2
    have hSU := r15HeapStable_extends hsu
    obtain ⟨r, A, h1, hA, hr, hUA, _⟩ := hgo .app U M M1 x z rv n xx zz
      he1 (by omega) (r15HeapStable_model hsu hS)
      (r15HeapExtends_value hSU hx) (r15HeapExtends_value hSU hzz)
    refine ⟨r, 1, A, ?_⟩
    unfold r15HeapBodyM
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨.fork ww xx, U, hread, ?_⟩
    exact map_some (fun root => (root, 1)) (go .app xx zz) h1
  | @tfork p M M1 M2 w x y z t yu result n1 n2 _ he1 he2 =>
    obtain ⟨uu, yy, hc, hu, hy⟩ := (r15HeapRead_fork_iff hS.1 a (.fork w x) y).1 hf
    obtain ⟨ww, xx, hcu, hw, hx⟩ := (r15HeapRead_fork_iff hS.1 uu w x).1 hu
    obtain ⟨zz, tt, hcz, hzz, htt⟩ := (r15HeapRead_fork_iff hS.1 b z t).1 hz
    have ec := Option.some.inj (hca.symm.trans hc)
    subst ca
    have eb := Option.some.inj (hcb.symm.trans hcz)
    subst cb
    obtain ⟨U, hread⟩ := r15HeapReadM_exists hcu
    have hsu := (r15HeapReadM_spec hread).2
    have hSU := r15HeapStable_extends hsu
    obtain ⟨yz, A1, h1, hA1, hyz, hUA1, _⟩ := hgo .app U M M1 y z yu n1 yy zz
      he1 (by omega) (r15HeapStable_model hsu hS)
      (r15HeapExtends_value hSU hy) (r15HeapExtends_value hSU hzz)
    obtain ⟨B1, hhold⟩ := r15HeapHold_exists A1 yz
    have hab := r15HeapHold_spec hhold
    have hB1 := r15HeapStable_model hab hA1
    have hSB1 := r15HeapExtends_trans (r15HeapExtends_trans hSU hUA1) (r15HeapStable_extends hab)
    obtain ⟨r, A2, h2, hA2, hr, hB1A2, _⟩ := hgo .app B1 M1 M2 yu t rv n2 yz tt
      he2 (by omega) hB1 (r15HeapExtends_value (r15HeapStable_extends hab) hyz)
      (r15HeapExtends_value hSB1 htt)
    obtain ⟨D, hdrop⟩ := r15HeapDrop_exists A2 yz
    refine ⟨r, 1, D, ?_⟩
    unfold r15HeapBodyM
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨.fork ww xx, U, hread, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨yz, A1, h1, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨(), B1, hhold, ?_⟩
    apply (r15HeapBind_iff _ _ _ _ _).2
    refine ⟨r, A2, h2, ?_⟩
    exact map_some (fun _ : Unit => (r, 1)) (r15HeapDropM yz) hdrop

/-- `n < fuel` really suffices: no tree-size or desired termination conclusion
is assumed. Every recursive constructor contributes one dispatch, while all
zero-dispatch cases are terminal. -/
theorem r15HeapEval_complete (fuel : Nat) :
    r15HeapGoComplete (r15HeapEval fuel) fuel := by
  induction fuel with
  | zero => intro p S M N f z v n a b he hn; omega
  | succ fuel ih =>
    intro p S M N f z v n a b he hn hS hf hz
    obtain ⟨q, U, hprep⟩ := r15HeapPrepare_exists hS hf hz
    have hrun : ∃ r T, r15HeapEval (fuel + 1) p a b S = some (r, T) := by
      cases q with
      | answer rr =>
        obtain ⟨T, h⟩ := r15HeapEval_answer_exists hprep
        exact ⟨rr, T, h⟩
      | dispatch ca cb =>
        obtain ⟨hsu, ha, hb, hm, hp⟩ := r15HeapPrepare_spec hS hf hz hprep
        have hU := r15HeapStable_model hsu hS
        have hSU := r15HeapStable_extends hsu
        obtain ⟨r, d, V, hbody⟩ := r15HeapBody_complete (r15HeapEval fuel) fuel ih he
          (by omega) hU (r15HeapExtends_value hSU hf) (r15HeapExtends_value hSU hz)
          (by simpa only [hsu.1] using ha) (by simpa only [hsu.1] using hb) hm hp
        obtain ⟨T, h⟩ := r15HeapEval_dispatch_exists hprep hbody
        exact ⟨r, T, h⟩
    obtain ⟨r, T, h⟩ := hrun
    obtain ⟨hm, hv, hx, hc⟩ := r15HeapEval_align hS hf hz he h
    exact ⟨r, T, h, hm, hv, hx, hc⟩

theorem r15HeapEvalMS_realize {p : Pos} {M N : Memo} {f z v : Tree} {n : Nat}
    (he : EvalMS p M f z v n N) (S : r15HeapMachine) (a b : Nat)
    (hS : r15HeapModel S M) (hf : r15HeapExpand S.store a = some f)
    (hz : r15HeapExpand S.store b = some z) :
    ∃ r T, r15HeapRun (n + 1) p S a b r T ∧ r15HeapModel T N ∧
      r15HeapExpand T.store r = some v ∧ r15HeapExtends S.store T.store ∧
      T.dispatches = S.dispatches + n :=
  r15HeapEval_complete (n + 1) p S M N f z v n a b he (by omega) hS hf hz

end Tree
end TreeCalculus

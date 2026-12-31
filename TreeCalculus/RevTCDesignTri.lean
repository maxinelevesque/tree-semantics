/-
# A reflective reversible tree calculus in six rules: branching without `tri`

The six-rule calculus of `RevTCDesignCore` has no `tri` rule. This module builds
RevCore's `tri a b c` (on `(t, r)`, run `a`, `b` or `c` as `t` is a leaf, a stem or a
fork, with the exit assertion that the output's left part has the same shape) as a
tree, exactly (`rtdRun_tri_iff`).

**Dispatch by `eval`.** A fork body `(τ, s)` is a case on `τ`: `rot s`, `seq` on `s`,
or `push s`. So the program `P t = (△, (t, s₀))`, built from the data `t`, runs one of
three rules according to the shape of `t`, and `eval` returns `t` untouched inside the
reversed program. Evaluating `P t`, rearranging, and evaluating the reversed program
`(△△, (t, s₀))` gives a permutation of a constant `K₀` that depends on the shape of
`t` only (`rtdDisp_run`): with `s₀ = seq assoc assocInv` (an identity, and, read as a
pair, `eval` followed by "pop `assocInv`") and `K₀ = (assoc, ((B, A), (C, △)))`,

* a leaf swaps `(B, A)` (`rot`),
* a stem swaps `(C, △)` (`seq`: `eval` runs `assoc` from the data),
* a fork swaps the two halves (`push`).

So the code at a fixed position of the permuted `K₀` is `A`, `B` or `C`.

**The branch.** `rtdPre A B C` maps `(t, r)` to `(code, ((t, r), J))`, where `code` and
the leftover `J` depend only on the shape of `t` (`rtdPre_iff`). `rtdMid` evaluates the
code on `(t, r)` and flips its marker back. `rtdTri a b c` is `rtdPre`, then `rtdMid`,
then `rtdPre` run backwards: the last step succeeds exactly when the output's left part
has the shape of `t`, because the three leftovers `J` are pairwise distinct. The codes
are `a`, `b`, `c` followed by the identity, so that they are forward-marked.

* `rtdS0`, `rtdDisp`, `rtdPermK`, `rtdDisp_run`   **dispatch by the shape of `t`**
* `rtdPre`, `rtdSel`, `rtdJ`, `rtdPre_iff`         select a code, with a leftover
* `rtdMid`, `rtdMid_iff`                           run the selected code
* `rtdTri`, `rtdRun_tri_iff`                       **RevCore's `tri`, exactly**
* `rtdRunN_tri`, `rtdRunN_tri'`                    the same with heights, for recursion
* `rtdRun_tri_leaf`, `rtdRun_tri_stem`, `rtdRun_tri_fork`, `rtdRun_tri_leafIn`,
  `rtdRun_tri_stemIn`
* `rtdOnAll`, `rtdRun_onAll_leaf`, `rtdRun_onAll_stem`, `rtdRun_onAll_fork`
                                                   RevCore's `on`, on all trees

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCDesignCore

namespace TreeCalculus
namespace RevTC
open Tree

/-! ## More height-indexed lemmas -/

theorem rtdRunN_flipOn {k : Nat} {a x y : Tree} (h : RtdRunN (k + 1) (rtdFlipOn a) x y) :
    ∃ p q p', x = fork p q ∧ RtdRunN k a p p' ∧ y = fork q p' := by
  obtain ⟨y₁, h1, h2⟩ := rtdRunN_seq h
  rw [rtdRun_push_iff.mp h1.toRun] at h2
  obtain ⟨k1, rfl, u, v, w, y₀, e, h3, rfl⟩ := rtdRunN_rot' h2
  cases e
  obtain ⟨k2, rfl, y₂, h4, h5⟩ := rtdRunN_seq' h3
  have h4 := h4.toRun
  rw [rtdRun_pop_iff] at h4
  cases h4
  exact ⟨_, _, _, rfl, h5.mono (by omega), rfl⟩

theorem rtdRunN_on {k : Nat} {a b x y : Tree} (h : RtdRunN (k + 1) (rtdOn a b) x y) :
    ∃ p q p' q', x = fork p q ∧ RtdRunN k a p p' ∧ RtdRunN k b q q' ∧ y = fork p' q' := by
  obtain ⟨y₁, h1, h2⟩ := rtdRunN_seq h
  cases k with
  | zero => exact absurd h1 rtdRunN_zero
  | succ k =>
    obtain ⟨p, q, p', rfl, g1, rfl⟩ := rtdRunN_flipOn h1
    obtain ⟨_, _, q', e, g2, rfl⟩ := rtdRunN_flipOn h2
    cases e
    exact ⟨_, _, _, _, rfl, g1.mono (by omega), g2.mono (by omega), rfl⟩

/-! ## Dispatch -/

/-- The dispatch code: an identity on pairs whose left part is a fork; read as a pair
`(a, b)` it is `eval` followed by "pop `assocInv`". -/
def rtdS0 : Tree := rtdSeq rtdAssoc rtdAssocInv

/-- `(t, s₀)` as a body, marked forward: the program built from `t`. -/
def rtdP (t : Tree) : Tree := fork leaf (fork t rtdS0)

/-- The rearrangement between the two evaluations. -/
def rtdMidP : Tree := rtdOn rtdId (rtdOn rtdId rtdSwap)

/-- **Dispatch.** `(P t, K) ↦ (P t, K')`: evaluate `P t`, rearrange, evaluate the reversed
program. -/
def rtdDisp : Tree := rtdSeq rtdEval (rtdSeq (rtdOn rtdId rtdMidP) rtdEval)

/-- The constant that is permuted. -/
def rtdK0 (A B C : Tree) : Tree := fork rtdAssoc (fork (fork B A) (fork C leaf))

/-- The permuted constant, by the shape of `t`. -/
def rtdPermK (A B C : Tree) : Tree → Tree
  | leaf => fork rtdAssoc (fork (fork A B) (fork C leaf))
  | stem _ => fork rtdAssoc (fork (fork B A) (fork leaf C))
  | fork _ _ => fork rtdAssoc (fork (fork C leaf) (fork B A))

theorem rtdAssoc_eq :
    rtdAssoc = fork (stem leaf) (fork (stem leaf) (fork (rtdRot rtdId) rtdSwap)) := rfl

theorem rtcRev_rtdAssoc : rtcRev rtdAssoc = rtdAssocInv := rtcRev_rtcRev _

/-- `s₀` fixes pairs whose left part is a fork. -/
theorem rtdRun_s0 {c₁ c₂ z : Tree} :
    RtdRun rtdS0 (fork (fork c₁ c₂) z) (fork (fork c₁ c₂) z) :=
  (rtdRun_assoc_fork.mpr rfl).seq (rtdRun_assocInv_fork.mpr rfl)

/-- Read as a pair `(△, b)`, the second part `b` of `s₀` pops `assocInv`. -/
theorem rtdRun_s0b {x : Tree} :
    RtdRun (fork (stem leaf) (fork rtdAssoc rtdAssocInv)) (fork rtdAssocInv x) x := by
  rw [rtdAssoc_eq]
  exact rtdRun_bwd_iff.mpr rfl

theorem rtdRun_midP {u v w s : Tree} :
    RtdRun rtdMidP (fork s (fork u (fork v w))) (fork s (fork u (fork w v))) :=
  rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, rtdRun_on_fork.mpr ⟨_, _,
    rtdRun_id_iff.mpr rfl, rtdRun_swap_fork.mpr rfl, rfl⟩, rfl⟩

/-- **Dispatch, by the shape of `t`.** -/
theorem rtdDisp_run (A B C t : Tree) :
    RtdRun rtdDisp (fork (rtdP t) (rtdK0 A B C)) (fork (rtdP t) (rtdPermK A B C t)) := by
  have hrev : rtcRev (rtcRev (rtdP t)) = rtdP t := rtcRev_rtcRev _
  match t with
  | leaf =>
    -- `rot s₀`: `(assoc, ((B, A), (C, △))) ↦ ((C, △), (assoc, (B, A)))`
    have arm : RtdRun (rtdP leaf) (rtdK0 A B C)
        (fork (fork C leaf) (fork rtdAssoc (fork B A))) :=
      rtdRun_rot_iff.mpr ⟨_, _, _, _, rfl, by rw [rtdAssoc_eq]; exact rtdRun_s0, rfl⟩
    have back : RtdRun (rtcRev (rtdP leaf)) (fork (fork C leaf) (fork rtdAssoc (fork A B)))
        (rtdPermK A B C leaf) :=
      rtdRun_bwd_iff.mpr ⟨_, _, _, _, rfl, by rw [rtdAssoc_eq]; exact rtdRun_s0, rfl⟩
    refine (rtdRun_eval_fork_iff.mpr ⟨_, rfl, arm⟩).seq <|
      (rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, rtdRun_midP, rfl⟩).seq ?_
    rw [← hrev]
    exact rtdRun_eval_fork_iff.mpr ⟨_, rfl, back⟩
  | stem k =>
    -- `seq`: `eval` runs `assoc` on the right part, then `assocInv` is popped
    have hev : ∀ z z', RtdRun rtdAssoc z z' →
        RtdRun rtdEval (fork rtdAssoc z) (fork rtdAssocInv z') := fun z z' h =>
      rtdRun_eval_fork_iff.mpr ⟨_, by rw [rtcRev_rtdAssoc], h⟩
    have arm : RtdRun (rtdP (stem k)) (rtdK0 A B C) (fork B (fork A (fork C leaf))) :=
      rtdRun_fwd_iff.mpr ⟨_, hev _ _ (rtdRun_assoc_fork.mpr rfl), rtdRun_s0b⟩
    have back : RtdRun (rtcRev (rtdP (stem k))) (fork B (fork A (fork leaf C)))
        (rtdPermK A B C (stem k)) :=
      rtdRun_bwd_iff.mpr ⟨_, hev _ _ (rtdRun_assoc_fork.mpr rfl), rtdRun_s0b⟩
    refine (rtdRun_eval_fork_iff.mpr ⟨_, rfl, arm⟩).seq <|
      (rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, rtdRun_midP, rfl⟩).seq ?_
    rw [← hrev]
    exact rtdRun_eval_fork_iff.mpr ⟨_, rfl, back⟩
  | fork t₁ t₂ =>
    -- `push s₀`
    have arm : RtdRun (rtdP (fork t₁ t₂)) (rtdK0 A B C) (fork rtdS0 (rtdK0 A B C)) :=
      rtdRun_fwd_iff.mpr rfl
    have mid : RtdRun rtdMidP (fork rtdS0 (rtdK0 A B C))
        (fork rtdS0 (rtdPermK A B C (fork t₁ t₂))) :=
      rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, rtdRun_on_fork.mpr ⟨_, _,
        rtdRun_id_iff.mpr rfl, rtdRun_swap_fork.mpr rfl, rfl⟩, rfl⟩
    have back : RtdRun (rtcRev (rtdP (fork t₁ t₂))) (fork rtdS0 (rtdPermK A B C (fork t₁ t₂)))
        (rtdPermK A B C (fork t₁ t₂)) :=
      rtdRun_bwd_iff.mpr rfl
    refine (rtdRun_eval_fork_iff.mpr ⟨_, rfl, arm⟩).seq <|
      (rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, mid, rfl⟩).seq ?_
    rw [← hrev]
    exact rtdRun_eval_fork_iff.mpr ⟨_, rfl, back⟩

/-! ## Selecting a code -/

/-- `t ↦ (△, (t, s₀))`. -/
def rtdMkP : Tree := rtdSeq (rtdPush rtdS0) (rtdSeq rtdSwap (rtdPush leaf))

theorem rtdRun_mkP {t : Tree} : RtdRun rtdMkP t (rtdP t) :=
  (rtdRun_push_iff.mpr rfl).seq ((rtdRun_swap_fork.mpr rfl).seq (rtdRun_push_iff.mpr rfl))

/-- `(a, ((p, q), w)) ↦ (p, (a, (q, w)))`. -/
def rtdExt : Tree := rtdSeq (rtdOn rtdId rtdAssoc) rtdXchg

theorem rtdRun_ext {a p q w : Tree} :
    RtdRun rtdExt (fork a (fork (fork p q) w)) (fork p (fork a (fork q w))) :=
  (rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, rtdRun_assoc_fork.mpr rfl, rfl⟩).seq
    (rtdRun_xchg_fork.mpr rfl)

/-- **Select.** `(t, r) ↦ (code, ((t, r), J))`, where the code is `A`, `B` or `C` and the
leftover `J` depends only on the shape of `t`. -/
def rtdPre (A B C : Tree) : Tree :=
  rtdSeq (rtdPush (rtdK0 A B C)) (rtdSeq rtdXchg (rtdSeq (rtdOn rtdMkP rtdId)
    (rtdSeq rtdAssocInv (rtdSeq (rtdOn rtdDisp rtdId) (rtdSeq rtdAssoc
      (rtdSeq (rtdOn (rtcRev rtdMkP) rtdId) (rtdSeq rtdXchg (rtdSeq rtdSwap
        (rtdSeq (rtdOn rtdId rtdExt) rtdXchg)))))))))

/-- The selected code. -/
def rtdSel (A B C : Tree) : Tree → Tree
  | leaf => A
  | stem _ => B
  | fork _ _ => C

/-- The leftover. -/
def rtdJ (A B C : Tree) : Tree → Tree
  | leaf => fork rtdAssoc (fork B (fork C leaf))
  | stem _ => fork rtdAssoc (fork A (fork leaf C))
  | fork _ _ => fork rtdAssoc (fork leaf (fork B A))

theorem rtdRun_pre (A B C t r : Tree) :
    RtdRun (rtdPre A B C) (fork t r) (fork (rtdSel A B C t) (fork (fork t r) (rtdJ A B C t))) := by
  have hE : RtdRun rtdExt (rtdPermK A B C t) (fork (rtdSel A B C t) (rtdJ A B C t)) := by
    match t with
    | leaf => exact rtdRun_ext
    | stem _ => exact rtdRun_ext
    | fork _ _ => exact rtdRun_ext
  exact (rtdRun_push_iff.mpr rfl).seq <| (rtdRun_xchg_fork.mpr rfl).seq <|
    (rtdRun_on_fork.mpr ⟨_, _, rtdRun_mkP, rtdRun_id_iff.mpr rfl, rfl⟩).seq <|
    (rtdRun_assocInv_fork.mpr rfl).seq <|
    (rtdRun_on_fork.mpr ⟨_, _, rtdDisp_run A B C t, rtdRun_id_iff.mpr rfl, rfl⟩).seq <|
    (rtdRun_assoc_fork.mpr rfl).seq <|
    (rtdRun_on_fork.mpr ⟨_, _, rtdRun_rev_iff.mpr rtdRun_mkP, rtdRun_id_iff.mpr rfl, rfl⟩).seq <|
    (rtdRun_xchg_fork.mpr rfl).seq <| (rtdRun_swap_fork.mpr rfl).seq <|
    (rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, hE, rfl⟩).seq
    (rtdRun_xchg_fork.mpr rfl)

/-- **Select, exactly.** -/
theorem rtdPre_iff {A B C x y : Tree} :
    RtdRun (rtdPre A B C) x y ↔
      ∃ t r, x = fork t r ∧ y = fork (rtdSel A B C t) (fork (fork t r) (rtdJ A B C t)) := by
  constructor
  · intro h
    have h' := h
    obtain ⟨_, h1, h2⟩ := rtdRun_seq_iff.mp h'
    rw [rtdRun_push_iff] at h1; subst h1
    obtain ⟨_, h3, -⟩ := rtdRun_seq_iff.mp h2
    obtain ⟨_, t, r, e, -⟩ := rtdRun_xchg_iff.mp h3
    cases e
    exact ⟨t, r, rfl, rtdRun_det (rtdRun_pre A B C t r) h⟩
  · rintro ⟨t, r, rfl, rfl⟩
    exact rtdRun_pre A B C t r

/-! ## Running the selected code -/

/-- `(code, z) ↦ (code, z')`, for a forward-marked code mapping `z` to `z'`. -/
def rtdRunCode : Tree := rtdSeq rtdEval (rtdOn rtdUnmk rtdId)

/-- `(code, (z, J)) ↦ (code, (z', J))`. -/
def rtdMid : Tree := rtdSeq rtdAssocInv (rtdSeq (rtdOn rtdRunCode rtdId) rtdAssoc)

theorem rtdRunCode_iff {q z w : Tree} :
    RtdRun rtdRunCode (fork (fork leaf q) z) w ↔
      ∃ z', RtdRun (fork leaf q) z z' ∧ w = fork (fork leaf q) z' := by
  constructor
  · intro h
    obtain ⟨_, h1, h2⟩ := rtdRun_seq_iff.mp h
    obtain ⟨z', rfl, he⟩ := rtdRun_eval_fork_iff.mp h1
    obtain ⟨_, _, g1, g2, rfl⟩ := rtdRun_on_fork.mp h2
    rw [rtcRev_fwd, rtdRun_unmk_fork] at g1
    rw [rtdRun_id_iff] at g2
    subst g1 g2
    exact ⟨_, he, rfl⟩
  · rintro ⟨z', h, rfl⟩
    refine (rtdRun_eval_fork_iff.mpr ⟨_, rfl, h⟩).seq ?_
    rw [rtcRev_fwd]
    exact rtdRun_on_fork.mpr ⟨_, _, rtdRun_unmk_fork.mpr rfl, rtdRun_id_iff.mpr rfl, rfl⟩

theorem rtdMid_iff {q z J w : Tree} :
    RtdRun rtdMid (fork (fork leaf q) (fork z J)) w ↔
      ∃ z', RtdRun (fork leaf q) z z' ∧ w = fork (fork leaf q) (fork z' J) := by
  constructor
  · intro h
    obtain ⟨_, h1, h2⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_assocInv_fork] at h1; subst h1
    obtain ⟨_, h3, h4⟩ := rtdRun_seq_iff.mp h2
    obtain ⟨_, _, g1, g2, rfl⟩ := rtdRun_on_fork.mp h3
    obtain ⟨z', g, rfl⟩ := rtdRunCode_iff.mp g1
    rw [rtdRun_id_iff] at g2; subst g2
    rw [rtdRun_assoc_fork] at h4; subst h4
    exact ⟨z', g, rfl⟩
  · rintro ⟨z', h, rfl⟩
    exact (rtdRun_assocInv_fork.mpr rfl).seq <|
      (rtdRun_on_fork.mpr ⟨_, _, rtdRunCode_iff.mpr ⟨z', h, rfl⟩, rtdRun_id_iff.mpr rfl, rfl⟩).seq
      (rtdRun_assoc_fork.mpr rfl)

/-! ## The branch -/

/-- A code `a` followed by the identity: forward-marked, with the runs of `a`. -/
def rtdWrap (a : Tree) : Tree := rtdSeq a rtdId

theorem rtdRun_wrap_iff {a x y : Tree} : RtdRun (rtdWrap a) x y ↔ RtdRun a x y := by
  simp only [rtdWrap, rtdRun_seq_iff, rtdRun_id_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- The selection step of `tri a b c`. -/
def rtdTriPre (a b c : Tree) : Tree := rtdPre (rtdWrap a) (rtdWrap b) (rtdWrap c)

/-- **RevCore's `tri`, as a tree of the six-rule calculus.** -/
def rtdTri (a b c : Tree) : Tree :=
  rtdSeq (rtdTriPre a b c) (rtdSeq rtdMid (rtcRev (rtdTriPre a b c)))

theorem rtdSel_fwd (a b c t : Tree) :
    ∃ q, rtdSel (rtdWrap a) (rtdWrap b) (rtdWrap c) t = fork leaf q := by
  match t with
  | leaf => exact ⟨_, rfl⟩
  | stem _ => exact ⟨_, rfl⟩
  | fork _ _ => exact ⟨_, rfl⟩

/-- The three leftovers are distinct, so the shape class is recovered from `J`. -/
theorem rtdJ_inj {a b c t t' : Tree}
    (h : rtdJ (rtdWrap a) (rtdWrap b) (rtdWrap c) t = rtdJ (rtdWrap a) (rtdWrap b) (rtdWrap c) t') :
    (t = leaf ∧ t' = leaf) ∨ (∃ u u', t = stem u ∧ t' = stem u') ∨
      (∃ u v u' v', t = fork u v ∧ t' = fork u' v') := by
  match t, t' with
  | leaf, leaf => exact .inl ⟨rfl, rfl⟩
  | stem _, stem _ => exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  | fork _ _, fork _ _ => exact .inr (.inr ⟨_, _, _, _, rfl, rfl⟩)
  | leaf, stem _ => simp [rtdJ, rtdWrap, rtdSeq] at h
  | leaf, fork _ _ => simp [rtdJ, rtdWrap, rtdSeq] at h
  | stem _, leaf => simp [rtdJ, rtdWrap, rtdSeq] at h
  | stem _, fork _ _ => simp [rtdJ, rtdWrap, rtdSeq] at h
  | fork _ _, leaf => simp [rtdJ, rtdWrap, rtdSeq] at h
  | fork _ _, stem _ => simp [rtdJ, rtdWrap, rtdSeq] at h

/-- The core of `tri`, with any run relation for the branch. -/
theorem rtdTri_core {a b c t r y : Tree} {S : Tree → Tree → Tree → Prop}
    (hS : ∀ X z', RtdRun (rtdSel (rtdWrap a) (rtdWrap b) (rtdWrap c) t) (fork t r) z' →
      X = rtdSel a b c t → S X (fork t r) z')
    (hy₂ : RtdRun (rtdSeq rtdMid (rtcRev (rtdTriPre a b c)))
      (fork (rtdSel (rtdWrap a) (rtdWrap b) (rtdWrap c) t)
        (fork (fork t r) (rtdJ (rtdWrap a) (rtdWrap b) (rtdWrap c) t))) y) :
    rtcTriRel S a b c (fork t r) y := by
  obtain ⟨q, hq⟩ := rtdSel_fwd a b c t
  obtain ⟨w, h1, h2⟩ := rtdRun_seq_iff.mp hy₂
  rw [hq] at h1
  obtain ⟨z', hz, rfl⟩ := rtdMid_iff.mp h1
  rw [rtdRun_rev_iff, rtdTriPre, rtdPre_iff] at h2
  obtain ⟨t', r', rfl, e⟩ := h2
  injection e with e1 e2
  injection e2 with e2 e3
  subst e2
  rw [← hq] at hz
  have hz' := hS _ _ hz rfl
  rcases rtdJ_inj e3 with ⟨rfl, rfl⟩ | ⟨u, u', rfl, rfl⟩ | ⟨u, v, u', v', rfl, rfl⟩
  · exact .inl ⟨_, _, rfl, rfl, hz'⟩
  · exact .inr (.inl ⟨_, _, _, _, rfl, rfl, hz'⟩)
  · exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, hz'⟩)

/-- **`tri`, exactly.** `rtdTri a b c` has the runs of RevCore's `tri a b c`, written as
in `RevTCCore`. -/
theorem rtdRun_tri_iff {a b c x y : Tree} :
    RtdRun (rtdTri a b c) x y ↔ rtcTriRel RtdRun a b c x y := by
  constructor
  · intro h
    obtain ⟨y₁, h1, h2⟩ := rtdRun_seq_iff.mp h
    rw [rtdTriPre, rtdPre_iff] at h1
    obtain ⟨t, r, rfl, rfl⟩ := h1
    refine rtdTri_core (S := RtdRun) (fun X z' hz e => ?_) h2
    subst e
    cases t <;> exact rtdRun_wrap_iff.mp hz
  · intro h
    have key : ∀ t r t' r' (X : Tree), X = rtdSel a b c t → rtdSel a b c t' = rtdSel a b c t →
        rtdJ (rtdWrap a) (rtdWrap b) (rtdWrap c) t' = rtdJ (rtdWrap a) (rtdWrap b) (rtdWrap c) t →
        rtdSel (rtdWrap a) (rtdWrap b) (rtdWrap c) t' = rtdSel (rtdWrap a) (rtdWrap b) (rtdWrap c) t →
        RtdRun X (fork t r) (fork t' r') →
        RtdRun (rtdTri a b c) (fork t r) (fork t' r') := by
      intro t r t' r' X hX _ hJ hS hrun
      obtain ⟨q, hq⟩ := rtdSel_fwd a b c t
      have hw : RtdRun (rtdSel (rtdWrap a) (rtdWrap b) (rtdWrap c) t) (fork t r) (fork t' r') := by
        subst hX
        cases t <;> exact rtdRun_wrap_iff.mpr hrun
      refine (rtdRun_pre _ _ _ t r).seq (RtdRun.seq (y := fork (rtdSel (rtdWrap a) (rtdWrap b)
        (rtdWrap c) t) (fork (fork t' r') (rtdJ (rtdWrap a) (rtdWrap b) (rtdWrap c) t))) ?_ ?_)
      · rw [hq] at hw ⊢
        exact rtdMid_iff.mpr ⟨_, hw, rfl⟩
      · rw [rtdRun_rev_iff, ← hJ, ← hS]
        exact rtdRun_pre _ _ _ t' r'
    rcases h with ⟨r, r', rfl, rfl, h⟩ | ⟨t, r, t', r', rfl, rfl, h⟩ |
      ⟨t₁, t₂, r, s₁, s₂, r', rfl, rfl, h⟩
    · exact key _ _ _ _ _ rfl rfl rfl rfl h
    · exact key _ _ _ _ _ rfl rfl rfl rfl h
    · exact key _ _ _ _ _ rfl rfl rfl rfl h

/-- Height-indexed `Mid`: the code runs lower down. -/
theorem rtdRunN_mid {k : Nat} {q z J w : Tree}
    (h : RtdRunN (k + 1) rtdMid (fork (fork leaf q) (fork z J)) w) :
    ∃ z', RtdRunN k (fork leaf q) z z' := by
  obtain ⟨_, h1, h2⟩ := rtdRunN_seq h
  rw [rtdRun_assocInv_fork.mp h1.toRun] at h2
  obtain ⟨k1, rfl, _, h3, -⟩ := rtdRunN_seq' h2
  cases k1 with
  | zero => exact absurd h3 rtdRunN_zero
  | succ k2 =>
    obtain ⟨_, _, _, _, e, g1, -, -⟩ := rtdRunN_on h3
    cases e
    obtain ⟨k3, rfl, _, g2, -⟩ := rtdRunN_seq' g1
    obtain ⟨k4, rfl, z', -, g3⟩ := rtdRunN_eval' g2
    exact ⟨z', g3.mono (by omega)⟩

/-- **`tri` at a height**: the branch runs lower down. -/
theorem rtdRunN_tri {a b c x y : Tree} {k : Nat} (h : RtdRunN (k + 1) (rtdTri a b c) x y) :
    rtcTriRel (RtdRunN k) a b c x y := by
  obtain ⟨y₁, h1, h2⟩ := rtdRunN_seq h
  have h1 := h1.toRun
  rw [rtdTriPre, rtdPre_iff] at h1
  obtain ⟨t, r, rfl, rfl⟩ := h1
  -- the branch's own run, at a lower height
  have hlow : ∃ z', RtdRunN k (rtdSel a b c t) (fork t r) z' := by
    obtain ⟨q, hq⟩ := rtdSel_fwd a b c t
    obtain ⟨k1, rfl, _, g1, -⟩ := rtdRunN_seq' h2
    cases k1 with
    | zero => exact absurd g1 rtdRunN_zero
    | succ k1 =>
      rw [hq] at g1
      obtain ⟨z', g⟩ := rtdRunN_mid g1
      rw [← hq] at g
      cases k1 with
      | zero => exact absurd g rtdRunN_zero
      | succ k1 =>
        have g' : RtdRunN k1 (rtdSel a b c t) (fork t r) z' := by
          cases t <;>
          · obtain ⟨_, g4, g5⟩ := rtdRunN_seq g
            rw [rtdRun_id_iff.mp g5.toRun]
            exact g4
        exact ⟨z', g'.mono (by omega)⟩
  obtain ⟨z', hz⟩ := hlow
  refine rtdTri_core (S := RtdRunN k) (fun X z'' hzz e => ?_) h2.toRun
  subst e
  have hw : RtdRun (rtdSel a b c t) (fork t r) z'' := by
    cases t <;> exact rtdRun_wrap_iff.mp hzz
  rw [rtdRun_det hz.toRun hw]
  exact hz

theorem rtdRunN_tri' {k : Nat} {a b c x y : Tree} (h : RtdRunN k (rtdTri a b c) x y) :
    ∃ k', k = k' + 1 ∧ rtcTriRel (RtdRunN k') a b c x y := by
  cases k with
  | zero => exact absurd h rtdRunN_zero
  | succ k => exact ⟨k, rfl, rtdRunN_tri h⟩

theorem rtdRun_tri_leaf {a b c r y : Tree} :
    RtdRun (rtdTri a b c) (fork leaf r) y ↔ ∃ r', y = fork leaf r' ∧ RtdRun a (fork leaf r) y := by
  rw [rtdRun_tri_iff]
  constructor
  · rintro (⟨_, r', -, rfl, h⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩)
    · exact ⟨r', rfl, h⟩
    · cases e
    · cases e
  · rintro ⟨r', rfl, h⟩
    exact .inl ⟨_, _, rfl, rfl, h⟩

theorem rtdRun_tri_stem {a b c t r y : Tree} :
    RtdRun (rtdTri a b c) (fork (stem t) r) y ↔
      ∃ t' r', y = fork (stem t') r' ∧ RtdRun b (fork (stem t) r) y := by
  rw [rtdRun_tri_iff]
  constructor
  · rintro (⟨_, _, e, -⟩ | ⟨_, _, t', r', -, rfl, h⟩ | ⟨_, _, _, _, _, _, e, -⟩)
    · cases e
    · exact ⟨t', r', rfl, h⟩
    · cases e
  · rintro ⟨t', r', rfl, h⟩
    exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩)

theorem rtdRun_tri_fork {a b c t₁ t₂ r y : Tree} :
    RtdRun (rtdTri a b c) (fork (fork t₁ t₂) r) y ↔
      ∃ s₁ s₂ r', y = fork (fork s₁ s₂) r' ∧ RtdRun c (fork (fork t₁ t₂) r) y := by
  rw [rtdRun_tri_iff]
  constructor
  · rintro (⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, s₁, s₂, r', -, rfl, h⟩)
    · cases e
    · cases e
    · exact ⟨s₁, s₂, r', rfl, h⟩
  · rintro ⟨s₁, s₂, r', rfl, h⟩
    exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, h⟩)

theorem rtdRun_tri_leafIn {a b c y : Tree} : ¬ RtdRun (rtdTri a b c) leaf y := by
  rw [rtdRun_tri_iff]
  rintro (⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩) <;> cases e

theorem rtdRun_tri_stemIn {a b c t y : Tree} : ¬ RtdRun (rtdTri a b c) (stem t) y := by
  rw [rtdRun_tri_iff]
  rintro (⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩) <;> cases e

/-! ## `on` on all trees -/

/-- `△ ↦ △`, `△u ↦ △(a u)`, `(u, v) ↦ (a u, b v)`. -/
def rtdOnAll (a b : Tree) : Tree :=
  rtdSeq (rtdPush leaf) (rtdSeq rtdSwap (rtdSeq
    (rtdTri rtdId (rtdOn (rtdSeq (rtcRev rtdStemP) (rtdSeq a rtdStemP)) rtdId) (rtdOn (rtdOn a b) rtdId))
    (rtdSeq rtdSwap (rtdPop leaf))))

theorem rtdRun_onAll_leaf {a b y : Tree} : RtdRun (rtdOnAll a b) leaf y ↔ y = leaf := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_push_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_swap_fork] at h1; subst h1
    obtain ⟨_, h2, h⟩ := rtdRun_seq_iff.mp h
    obtain ⟨r', rfl, h2⟩ := rtdRun_tri_leaf.mp h2
    rw [rtdRun_id_iff] at h2; cases h2
    obtain ⟨_, h3, h4⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_swap_fork] at h3; subst h3
    rw [rtdRun_pop_iff] at h4; cases h4; rfl
  · rintro rfl
    exact (rtdRun_push_iff.mpr rfl).seq <| (rtdRun_swap_fork.mpr rfl).seq <|
      (rtdRun_tri_leaf.mpr ⟨_, rfl, rtdRun_id_iff.mpr rfl⟩).seq <|
      (rtdRun_swap_fork.mpr rfl).seq (rtdRun_pop_iff.mpr rfl)

theorem rtdRun_onAll_stem {a b u y : Tree} :
    RtdRun (rtdOnAll a b) (stem u) y ↔ ∃ u', RtdRun a u u' ∧ y = stem u' := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_push_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_swap_fork] at h1; subst h1
    obtain ⟨_, h2, h⟩ := rtdRun_seq_iff.mp h
    obtain ⟨t', r', rfl, h2⟩ := rtdRun_tri_stem.mp h2
    obtain ⟨p', q', g1, g2, e⟩ := rtdRun_on_fork.mp h2
    rw [rtdRun_id_iff] at g2; subst g2
    obtain ⟨_, k1, k⟩ := rtdRun_seq_iff.mp g1
    rw [rtdRun_stemInv_iff] at k1; cases k1
    obtain ⟨u', k2, k3⟩ := rtdRun_seq_iff.mp k
    rw [rtdRun_stemP_iff] at k3; subst k3
    cases e
    obtain ⟨_, h3, h4⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_swap_fork] at h3; subst h3
    rw [rtdRun_pop_iff] at h4; cases h4
    exact ⟨_, k2, rfl⟩
  · rintro ⟨u', h, rfl⟩
    exact (rtdRun_push_iff.mpr rfl).seq <| (rtdRun_swap_fork.mpr rfl).seq <|
      (rtdRun_tri_stem.mpr ⟨_, _, rfl, rtdRun_on_fork.mpr ⟨_, _,
        (rtdRun_stemInv_iff.mpr rfl).seq (h.seq (rtdRun_stemP_iff.mpr rfl)),
        rtdRun_id_iff.mpr rfl, rfl⟩⟩).seq <|
      (rtdRun_swap_fork.mpr rfl).seq (rtdRun_pop_iff.mpr rfl)

theorem rtdRun_onAll_fork {a b u v y : Tree} :
    RtdRun (rtdOnAll a b) (fork u v) y ↔
      ∃ u' v', RtdRun a u u' ∧ RtdRun b v v' ∧ y = fork u' v' := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_push_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_swap_fork] at h1; subst h1
    obtain ⟨_, h2, h⟩ := rtdRun_seq_iff.mp h
    obtain ⟨s₁, s₂, r', rfl, h2⟩ := rtdRun_tri_fork.mp h2
    obtain ⟨p', q', g1, g2, e⟩ := rtdRun_on_fork.mp h2
    rw [rtdRun_id_iff] at g2; subst g2
    obtain ⟨u', v', k1, k2, rfl⟩ := rtdRun_on_fork.mp g1
    cases e
    obtain ⟨_, h3, h4⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_swap_fork] at h3; subst h3
    rw [rtdRun_pop_iff] at h4; cases h4
    exact ⟨_, _, k1, k2, rfl⟩
  · rintro ⟨u', v', h1, h2, rfl⟩
    exact (rtdRun_push_iff.mpr rfl).seq <| (rtdRun_swap_fork.mpr rfl).seq <|
      (rtdRun_tri_fork.mpr ⟨_, _, _, rfl, rtdRun_on_fork.mpr ⟨_, _,
        rtdRun_on_fork.mpr ⟨_, _, h1, h2, rfl⟩, rtdRun_id_iff.mpr rfl, rfl⟩⟩).seq <|
      (rtdRun_swap_fork.mpr rfl).seq (rtdRun_pop_iff.mpr rfl)

end RevTC
end TreeCalculus

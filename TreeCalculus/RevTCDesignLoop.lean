/-
# A reflective reversible tree calculus in six rules: iteration from reflection

RevCore's Janus loop as a tree of the six-rule calculus (`rtdLoop_iff`), by the
construction of `RevTCLoop` (count, step back, uncount, with recursion through `eval`
and a helper `(△△, ((△, △), P))` in the data), carried over to the rules of
`RevTCDesignCore`. Branching uses `rtdTri` of `RevTCDesignTri`, which is built from
`eval` instead of `tri` rules. The generic notions (`RtcChain`, `RtcIterN`,
`rtcClsFlag`) are those of `RevTCLoop`.

* `rtdCls`, `rtdCls_iff`          classifying a state as end-tagged or untagged
* `rtdHelpB`, `rtdCall`, `rtdCall_intro`, `rtdRunN_call`   recursion through `eval`
* `rtdCnt`, `rtdCnt_iff`          the loop with a step count, exactly
* `rtdRep`, `rtdRep_iff`          counted repetition
* `rtdTop`, `rtdTop_iff`          supplying the helper
* `rtdLoop`, `rtdLoop_iff`, `rtdLoop_iff_chain`   **Janus loops are trees of the six-rule
                                  calculus, exactly**

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCDesignTri

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Tagged startTag endTag tag Mid Chain startTag_not endTag_not mid_not)

/-! ## Classifying a state -/

/-- `(t, (q, △△)) ↦ (t, (q, △))`: set the flag to "end". -/
def rtdSetEnd : Tree := rtdOn rtdId (rtdOn rtdId (rtcRev rtdStemP))

theorem rtdRun_setEnd {t q : Tree} :
    RtdRun rtdSetEnd (fork t (fork q (stem leaf))) (fork t (fork q leaf)) :=
  rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl,
    rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl, rtdRun_stemInv_iff.mpr rfl, rfl⟩, rfl⟩

/-- On `(△, (q, f))`: the start tag fails; the end tag sets the flag. -/
def rtdClsLeaf (d : Bool) : Tree := if d then rtdSetEnd else rtdFail

/-- On `(△△, (q, f))`, inside the stem case. -/
def rtdClsStemLeaf (d : Bool) : Tree := if d then rtdFail else rtdSetEnd

/-- On `(△u, (q, f))`: look at `u`. -/
def rtdClsStem (d : Bool) : Tree :=
  rtdSeq rtdUnmk (rtdSeq (rtdTri (rtdClsStemLeaf d) rtdId rtdId) rtdMk)

/-- On `((t, q), f)`: look at `t`. -/
def rtdClsFork (d : Bool) : Tree :=
  rtdSeq rtdAssoc (rtdSeq (rtdTri (rtdClsLeaf d) (rtdClsStem d) rtdId) rtdAssocInv)

/-- **Classify.** `y ↦ (△, y)` if `y` carries the end tag, `(△△, y)` if it carries
neither tag; no output if it carries the start tag. -/
def rtdCls (d : Bool) : Tree :=
  rtdSeq (rtdPush (stem leaf)) (rtdSeq rtdSwap (rtdSeq (rtdTri rtdId rtdId (rtdClsFork d)) rtdSwap))

theorem rtdCls_of_fork {d : Bool} {t q f : Tree}
    (h : RtdRun (rtdTri (rtdClsLeaf d) (rtdClsStem d) rtdId) (fork t (fork q (stem leaf)))
      (fork t (fork q f))) :
    RtdRun (rtdCls d) (fork t q) (fork f (fork t q)) :=
  (rtdRun_push_iff.mpr rfl).seq <| (rtdRun_swap_fork.mpr rfl).seq <|
    (rtdRun_tri_fork.mpr ⟨_, _, _, rfl,
      (rtdRun_assoc_iff.mpr ⟨_, _, _, rfl, rfl⟩).seq
        (h.seq (rtdRun_assocInv_iff.mpr ⟨_, _, _, rfl, rfl⟩))⟩).seq
    (rtdRun_swap_fork.mpr rfl)

theorem rtdCls_stem_of {d : Bool} {u q f : Tree}
    (h : RtdRun (rtdTri (rtdClsStemLeaf d) rtdId rtdId) (fork u (fork q (stem leaf)))
      (fork u (fork q f))) :
    RtdRun (rtdClsStem d) (fork (stem u) (fork q (stem leaf))) (fork (stem u) (fork q f)) :=
  (rtdRun_unmk_fork.mpr rfl).seq (h.seq (rtdRun_mk_fork.mpr rfl))

/-- Every state that does not carry the start tag is classified. -/
theorem rtdCls_run {d : Bool} {y f : Tree} (hf : rtcClsFlag d y = some f) :
    RtdRun (rtdCls d) y (fork f y) := by
  have idr : ∀ x, RtdRun rtdId x x := fun x => rtdRun_id_iff.mpr rfl
  match y, d with
  | leaf, _ =>
    cases hf
    exact (rtdRun_push_iff.mpr rfl).seq <| (rtdRun_swap_fork.mpr rfl).seq <|
      (rtdRun_tri_leaf.mpr ⟨_, rfl, idr _⟩).seq (rtdRun_swap_fork.mpr rfl)
  | stem t, _ =>
    cases hf
    exact (rtdRun_push_iff.mpr rfl).seq <| (rtdRun_swap_fork.mpr rfl).seq <|
      (rtdRun_tri_stem.mpr ⟨_, _, rfl, idr _⟩).seq (rtdRun_swap_fork.mpr rfl)
  | fork leaf q, true =>
    cases hf
    exact rtdCls_of_fork (rtdRun_tri_leaf.mpr ⟨_, rfl, rtdRun_setEnd⟩)
  | fork leaf q, false => cases hf
  | fork (stem leaf) q, false =>
    cases hf
    exact rtdCls_of_fork (rtdRun_tri_stem.mpr ⟨_, _, rfl,
      rtdCls_stem_of (rtdRun_tri_leaf.mpr ⟨_, rfl, rtdRun_setEnd⟩)⟩)
  | fork (stem leaf) q, true => cases hf
  | fork (stem (stem s)) q, _ =>
    cases hf
    exact rtdCls_of_fork (rtdRun_tri_stem.mpr ⟨_, _, rfl,
      rtdCls_stem_of (rtdRun_tri_stem.mpr ⟨_, _, rfl, idr _⟩)⟩)
  | fork (stem (fork s s')) q, _ =>
    cases hf
    exact rtdCls_of_fork (rtdRun_tri_stem.mpr ⟨_, _, rfl,
      rtdCls_stem_of (rtdRun_tri_fork.mpr ⟨_, _, _, rfl, idr _⟩)⟩)
  | fork (fork a b) q, _ =>
    cases hf
    exact rtdCls_of_fork (rtdRun_tri_fork.mpr ⟨_, _, _, rfl, idr _⟩)

/-- States carrying the start tag are not classified. -/
theorem rtdCls_none {d : Bool} {y w : Tree} (hy : Tagged (startTag d) y) :
    ¬ RtdRun (rtdCls d) y w := by
  intro h
  obtain ⟨_, h0, h⟩ := rtdRun_seq_iff.mp h
  rw [rtdRun_push_iff] at h0; subst h0
  obtain ⟨_, h1, h⟩ := rtdRun_seq_iff.mp h
  rw [rtdRun_swap_fork] at h1; subst h1
  obtain ⟨_, h2, -⟩ := rtdRun_seq_iff.mp h
  match y, d, hy with
  | fork leaf q, false, _ =>
    obtain ⟨_, _, _, -, h2⟩ := rtdRun_tri_fork.mp h2
    obtain ⟨_, g0, g⟩ := rtdRun_seq_iff.mp h2
    rw [rtdRun_assoc_iff] at g0
    obtain ⟨_, _, _, e, rfl⟩ := g0
    cases e
    obtain ⟨_, g1, -⟩ := rtdRun_seq_iff.mp g
    obtain ⟨_, -, g1⟩ := rtdRun_tri_leaf.mp g1
    exact rtdRun_fail g1
  | fork (stem leaf) q, true, _ =>
    obtain ⟨_, _, _, -, h2⟩ := rtdRun_tri_fork.mp h2
    obtain ⟨_, g0, g⟩ := rtdRun_seq_iff.mp h2
    rw [rtdRun_assoc_iff] at g0
    obtain ⟨_, _, _, e, rfl⟩ := g0
    cases e
    obtain ⟨_, g1, -⟩ := rtdRun_seq_iff.mp g
    obtain ⟨_, _, -, g1⟩ := rtdRun_tri_stem.mp g1
    obtain ⟨_, k0, k⟩ := rtdRun_seq_iff.mp g1
    rw [rtdRun_unmk_fork] at k0; subst k0
    obtain ⟨_, k1, -⟩ := rtdRun_seq_iff.mp k
    obtain ⟨_, -, k1⟩ := rtdRun_tri_leaf.mp k1
    exact rtdRun_fail k1

/-- **Classification, exactly.** -/
theorem rtdCls_iff {d : Bool} {y w : Tree} :
    RtdRun (rtdCls d) y w ↔
      (Tagged (endTag d) y ∧ w = fork leaf y) ∨ (Mid d y ∧ w = fork (stem leaf) y) := by
  constructor
  · intro h
    cases hf : rtcClsFlag d y with
    | none => exact absurd h (rtdCls_none ((rtcClsFlag_none d y).mp hf))
    | some f =>
      have := rtdRun_det (rtdCls_run hf) h
      subst this
      rcases (rtcClsFlag_spec d y f).mp hf with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact .inl ⟨h1, rfl⟩
      · exact .inr ⟨h1, rfl⟩
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact rtdCls_run ((rtcClsFlag_spec d y _).mpr (.inl ⟨h1, rfl⟩))
    · exact rtdCls_run ((rtcClsFlag_spec d y _).mpr (.inr ⟨h1, rfl⟩))

/-! ## Recursion through `eval` -/

/-- The helper for `P`, as it sits in the data: `(△△, ((△, △), P))`, the reversal of "push
`P`". -/
def rtdHelpB (P : Tree) : Tree := rtcRev (rtdPush P)

theorem rtdHelpB_eq (P : Tree) : rtdHelpB P = fork (stem leaf) (fork (fork leaf leaf) P) := rfl

/-- `(H', y) ↦ (P, (H', y))`. -/
def rtdCallPre : Tree := rtdSeq (rtdOn rtdUnmk rtdId) (rtdSeq rtdEval rtdXchg)

/-- `(rtcRev P, (H', z)) ↦ (H', z)`. -/
def rtdCallPost : Tree :=
  rtdSeq rtdXchg (rtdSeq (rtdOn rtdId (rtdOn rtdUnmk rtdId)) (rtdSeq rtdEval (rtdOn rtdMk rtdId)))

/-- **The call.** On `(H', y)` with `H' = rtdHelpB P` for a forward-marked `P = (△, q)`,
run `P` on `(H', y)`. -/
def rtdCall : Tree := rtdSeq rtdCallPre (rtdSeq rtdEval rtdCallPost)

theorem rtdCallPre_iff {P y w : Tree} :
    RtdRun rtdCallPre (fork (rtdHelpB P) y) w ↔ w = fork P (fork (rtdHelpB P) y) := by
  have hrun : RtdRun rtdCallPre (fork (rtdHelpB P) y) (fork P (fork (rtdHelpB P) y)) :=
    (rtdRun_on_fork.mpr ⟨_, _, rtdRun_unmk_fork.mpr rfl, rtdRun_id_iff.mpr rfl, rfl⟩).seq <|
      (rtdRun_eval_fork_iff.mpr ⟨_, rfl, rtdRun_push_iff.mpr rfl⟩).seq
      (rtdRun_xchg_fork.mpr rfl)
  exact ⟨fun h => rtdRun_det hrun h, fun h => h ▸ hrun⟩

theorem rtdCallPost_run {q z : Tree} :
    RtdRun rtdCallPost (fork (rtcRev (fork leaf q)) (fork (rtdHelpB (fork leaf q)) z))
      (fork (rtdHelpB (fork leaf q)) z) :=
  (rtdRun_xchg_fork.mpr rfl).seq <|
    (rtdRun_on_fork.mpr ⟨_, _, rtdRun_id_iff.mpr rfl,
      rtdRun_on_fork.mpr ⟨_, _, rtdRun_unmk_fork.mpr rfl, rtdRun_id_iff.mpr rfl, rfl⟩, rfl⟩).seq <|
    (rtdRun_eval_fork_iff.mpr ⟨_, rfl, rtdRun_pop_iff.mpr rfl⟩).seq
    (rtdRun_on_fork.mpr ⟨_, _, rtdRun_mk_fork.mpr rfl, rtdRun_id_iff.mpr rfl, rfl⟩)

theorem rtdCallPost_iff {q z w : Tree} :
    RtdRun rtdCallPost (fork (rtcRev (fork leaf q)) (fork (rtdHelpB (fork leaf q)) z)) w ↔
      w = fork (rtdHelpB (fork leaf q)) z :=
  ⟨fun h => rtdRun_det rtdCallPost_run h, fun h => by subst h; exact rtdCallPost_run⟩

/-- A run of `P` gives a run of the call. -/
theorem rtdCall_intro {q y z : Tree}
    (h : RtdRun (fork leaf q) (fork (rtdHelpB (fork leaf q)) y) (fork (rtdHelpB (fork leaf q)) z)) :
    RtdRun rtdCall (fork (rtdHelpB (fork leaf q)) y) (fork (rtdHelpB (fork leaf q)) z) :=
  (rtdCallPre_iff.mpr rfl).seq <|
    (rtdRun_eval_fork_iff.mpr ⟨_, rfl, h⟩).seq rtdCallPost_run

/-- **The call at a height**: it runs `P` lower down, then the clean-up. -/
theorem rtdRunN_call {k : Nat} {P y w : Tree} (h : RtdRunN k rtdCall (fork (rtdHelpB P) y) w) :
    ∃ v, RtdRunN k P (fork (rtdHelpB P) y) v ∧ RtdRun rtdCallPost (fork (rtcRev P) v) w := by
  obtain ⟨k1, rfl, s, h1, h2⟩ := rtdRunN_seq' h
  have := rtdCallPre_iff.mp h1.toRun
  subst this
  obtain ⟨k2, rfl, s', h3, h4⟩ := rtdRunN_seq' h2
  obtain ⟨k3, rfl, v, rfl, h5⟩ := rtdRunN_eval' h3
  exact ⟨v, h5.mono (by omega), h4.toRun⟩

/-- Act on the right part: `(H', s) ↦ (H', X s)`. -/
def rtdLift (X : Tree) : Tree := rtdOn rtdId X

@[simp] theorem rtdRun_lift_fork {X h s w : Tree} :
    RtdRun (rtdLift X) (fork h s) w ↔ ∃ s', RtdRun X s s' ∧ w = fork h s' := by
  rw [rtdLift, rtdRun_on_fork]
  constructor
  · rintro ⟨_, s', e, h2, rfl⟩; rw [rtdRun_id_iff] at e; subst e; exact ⟨s', h2, rfl⟩
  · rintro ⟨s', h2, rfl⟩; exact ⟨_, _, rtdRun_id_iff.mpr rfl, h2, rfl⟩

/-! ## Counting -/

/-- The recursive branch of the count: `(△△, (H', y)) ↦ (△n, (H', z))` where the call
gives `(H', (n, z))`. -/
def rtdCntMid : Tree :=
  rtdSeq rtdUnmk (rtdSeq (rtdPop leaf) (rtdSeq rtdCall (rtdSeq rtdXchg rtdMk)))

/-- **The count**, on `(H', x)` with `H'` its own helper: run `A`, classify, and stop
with `0` at the end tag or call itself and add one. -/
def rtdCnt (d : Bool) (A : Tree) : Tree :=
  rtdSeq (rtdLift A) (rtdSeq (rtdLift (rtdCls d))
    (rtdSeq rtdXchg (rtdSeq (rtdTri rtdId rtdCntMid rtdFail) rtdXchg)))

theorem rtdCnt_fwd (d : Bool) (A : Tree) : rtdCnt d A = fork leaf (fork (stem leaf) (fork (rtdLift A)
    (rtdSeq (rtdLift (rtdCls d)) (rtdSeq rtdXchg (rtdSeq (rtdTri rtdId rtdCntMid rtdFail) rtdXchg))))) :=
  rfl

theorem rtdCnt_intro {d : Bool} {A x z : Tree} {n : Nat}
    (h : RtcIterN (RtdRun A) d x n z) :
    RtdRun (rtdCnt d A) (fork (rtdHelpB (rtdCnt d A)) x)
      (fork (rtdHelpB (rtdCnt d A)) (fork (tag n) z)) := by
  obtain ⟨hc, ht⟩ := h
  induction hc with
  | @one x z hr =>
    exact (rtdRun_lift_fork.mpr ⟨_, hr, rfl⟩).seq <|
      (rtdRun_lift_fork.mpr ⟨_, rtdCls_iff.mpr (.inl ⟨ht, rfl⟩), rfl⟩).seq <|
      (rtdRun_xchg_fork.mpr rfl).seq <|
      (rtdRun_tri_leaf.mpr ⟨_, rfl, rtdRun_id_iff.mpr rfl⟩).seq (rtdRun_xchg_fork.mpr rfl)
  | @cons x y n z hr hm _ ih =>
    rw [rtdCnt_fwd] at ih ⊢
    refine (rtdRun_lift_fork.mpr ⟨_, hr, rfl⟩).seq <|
      (rtdRun_lift_fork.mpr ⟨_, rtdCls_iff.mpr (.inr ⟨hm, rfl⟩), rfl⟩).seq <|
      (rtdRun_xchg_fork.mpr rfl).seq <|
      (rtdRun_tri_stem.mpr ⟨_, _, rfl, ?_⟩).seq (rtdRun_xchg_fork.mpr rfl)
    exact (rtdRun_unmk_fork.mpr rfl).seq <| (rtdRun_pop_iff.mpr rfl).seq <|
      (rtdCall_intro (ih ht)).seq <| (rtdRun_xchg_fork.mpr rfl).seq (rtdRun_mk_fork.mpr rfl)

theorem rtdCnt_elimN {d : Bool} {A : Tree} :
    ∀ (k : Nat) {x w : Tree}, RtdRunN k (rtdCnt d A) (fork (rtdHelpB (rtdCnt d A)) x) w →
      ∃ n z, RtcIterN (RtdRun A) d x n z ∧ w = fork (rtdHelpB (rtdCnt d A)) (fork (tag n) z)
  | 0, _, _, h => absurd h rtdRunN_zero
  | k + 1, x, w, h => by
    have IH : ∀ {x w : Tree}, RtdRunN k (rtdCnt d A) (fork (rtdHelpB (rtdCnt d A)) x) w →
        ∃ n z, RtcIterN (RtdRun A) d x n z ∧ w = fork (rtdHelpB (rtdCnt d A)) (fork (tag n) z) :=
      fun h => rtdCnt_elimN k h
    obtain ⟨s1, h1, h⟩ := rtdRunN_seq h
    obtain ⟨y, hA, rfl⟩ := rtdRun_lift_fork.mp h1.toRun
    obtain ⟨k1, rfl, s2, h2, h⟩ := rtdRunN_seq' h
    obtain ⟨fy, hc, rfl⟩ := rtdRun_lift_fork.mp h2.toRun
    obtain ⟨k2, rfl, s3, h3, h⟩ := rtdRunN_seq' h
    rcases rtdCls_iff.mp hc with ⟨hend, rfl⟩ | ⟨hmid, rfl⟩
    · replace h3 := h3.toRun; rw [rtdRun_xchg_fork] at h3; subst h3
      obtain ⟨k3, rfl, s4, h4, h5⟩ := rtdRunN_seq' h
      obtain ⟨k4, rfl, hb⟩ := rtdRunN_tri' h4
      rcases hb with ⟨_, r', -, rfl, g⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩
      · have := rtdRun_id_iff.mp g.toRun
        cases this
        have := rtdRun_xchg_fork.mp h5.toRun
        subst this
        exact ⟨0, y, ⟨.one hA, hend⟩, rfl⟩
      · cases e
      · cases e
    · replace h3 := h3.toRun; rw [rtdRun_xchg_fork] at h3; subst h3
      obtain ⟨k3, rfl, s4, h4, h5⟩ := rtdRunN_seq' h
      obtain ⟨k4, rfl, hb⟩ := rtdRunN_tri' h4
      rcases hb with ⟨_, _, e, -⟩ | ⟨_, _, t', r', -, rfl, g⟩ | ⟨_, _, _, _, _, _, e, -⟩
      · cases e
      · obtain ⟨k5, rfl, g1, g1h, g⟩ := rtdRunN_seq' g
        rw [rtdRun_unmk_fork.mp g1h.toRun] at g
        obtain ⟨k6, rfl, g2, g2h, g⟩ := rtdRunN_seq' g
        have e2 := rtdRun_pop_iff.mp g2h.toRun
        cases e2
        obtain ⟨k7, rfl, g3, g3h, g⟩ := rtdRunN_seq' g
        obtain ⟨v, hv, hpost⟩ := rtdRunN_call g3h
        obtain ⟨n, z, hiter, rfl⟩ := IH (hv.mono (by omega))
        rw [rtdCnt_fwd] at hpost
        have := rtdCallPost_iff.mp hpost
        rw [← rtdCnt_fwd] at this
        subst this
        obtain ⟨k8, rfl, g4, g4h, g5⟩ := rtdRunN_seq' g
        have := rtdRun_xchg_fork.mp g4h.toRun
        subst this
        have := rtdRun_mk_fork.mp g5.toRun
        cases this
        have := rtdRun_xchg_fork.mp h5.toRun
        subst this
        exact ⟨n + 1, z, ⟨.cons hA hmid hiter.1, hiter.2⟩, rfl⟩
      · cases e

/-- **The count, exactly.** On `(H', x)`, where `H'` is the helper of the count itself,
the output is `(H', (n, z))` exactly when the loop from `x` reaches the end-tagged
state `z` in `n + 1` steps through untagged states. -/
theorem rtdCnt_iff {d : Bool} {A x w : Tree} :
    RtdRun (rtdCnt d A) (fork (rtdHelpB (rtdCnt d A)) x) w ↔
      ∃ n z, RtcIterN (RtdRun A) d x n z ∧ w = fork (rtdHelpB (rtdCnt d A)) (fork (tag n) z) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := rtdRun_iff_exists_runN.mp h
    exact rtdCnt_elimN k hk
  · rintro ⟨n, z, h, rfl⟩
    exact rtdCnt_intro h

/-! ## Counted repetition -/

/-- The recursive branch: `(△m, (H', z)) ↦ (△m, (H', z'))` where `B` runs once and the
call runs `B` another `m + 1` times. -/
def rtdRepStep (B : Tree) : Tree :=
  rtdSeq rtdUnmk (rtdSeq (rtdLift (rtdLift B)) (rtdSeq rtdXchg (rtdSeq rtdCall (rtdSeq rtdXchg rtdMk))))

/-- **Counted repetition**, on `(H', (n, z))`: run `B` `n + 1` times on `z`. -/
def rtdRep (B : Tree) : Tree :=
  rtdSeq rtdXchg (rtdSeq (rtdTri (rtdLift (rtdLift B)) (rtdRepStep B) rtdFail) rtdXchg)

theorem rtdRep_fwd (B : Tree) : rtdRep B = fork leaf (fork (stem leaf) (fork rtdXchg
    (rtdSeq (rtdTri (rtdLift (rtdLift B)) (rtdRepStep B) rtdFail) rtdXchg))) := rfl

theorem rtdRep_intro {B z z' : Tree} {n : Nat}
    (h : RtcChain (RtdRun B) (fun _ => True) z n z') :
    RtdRun (rtdRep B) (fork (rtdHelpB (rtdRep B)) (fork (tag n) z))
      (fork (rtdHelpB (rtdRep B)) (fork (tag n) z')) := by
  induction h with
  | one hr =>
    exact (rtdRun_xchg_fork.mpr rfl).seq <|
      (rtdRun_tri_leaf.mpr ⟨_, rfl, rtdRun_lift_fork.mpr ⟨_, rtdRun_lift_fork.mpr ⟨_, hr, rfl⟩, rfl⟩⟩).seq
      (rtdRun_xchg_fork.mpr rfl)
  | @cons z y n z' hr _ _ ih =>
    rw [rtdRep_fwd] at ih ⊢
    refine (rtdRun_xchg_fork.mpr rfl).seq <|
      (rtdRun_tri_stem.mpr ⟨_, _, rfl, ?_⟩).seq (rtdRun_xchg_fork.mpr rfl)
    exact (rtdRun_unmk_fork.mpr rfl).seq <|
      (rtdRun_lift_fork.mpr ⟨_, rtdRun_lift_fork.mpr ⟨_, hr, rfl⟩, rfl⟩).seq <|
      (rtdRun_xchg_fork.mpr rfl).seq <| (rtdCall_intro ih).seq <|
      (rtdRun_xchg_fork.mpr rfl).seq (rtdRun_mk_fork.mpr rfl)

theorem rtdRep_elimN {B : Tree} :
    ∀ (k : Nat) {m z w : Tree}, RtdRunN k (rtdRep B) (fork (rtdHelpB (rtdRep B)) (fork m z)) w →
      ∃ n z', m = tag n ∧ RtcChain (RtdRun B) (fun _ => True) z n z' ∧
        w = fork (rtdHelpB (rtdRep B)) (fork m z')
  | 0, _, _, _, h => absurd h rtdRunN_zero
  | k + 1, m, z, w, h => by
    have IH : ∀ {m z w : Tree}, RtdRunN k (rtdRep B) (fork (rtdHelpB (rtdRep B)) (fork m z)) w →
        ∃ n z', m = tag n ∧ RtcChain (RtdRun B) (fun _ => True) z n z' ∧
          w = fork (rtdHelpB (rtdRep B)) (fork m z') :=
      fun h => rtdRep_elimN k h
    obtain ⟨s1, h1, h⟩ := rtdRunN_seq h
    have := rtdRun_xchg_fork.mp h1.toRun
    subst this
    obtain ⟨k1, rfl, s2, h2, h3⟩ := rtdRunN_seq' h
    obtain ⟨k2, rfl, hb⟩ := rtdRunN_tri' h2
    rcases hb with ⟨r, r', e, rfl, g⟩ | ⟨t, r, t', r', e, rfl, g⟩ | ⟨_, _, _, _, _, _, -, -, g⟩
    · cases e
      obtain ⟨s', g1, e'⟩ := rtdRun_lift_fork.mp g.toRun
      obtain ⟨z', g2, rfl⟩ := rtdRun_lift_fork.mp g1
      cases e'
      have := rtdRun_xchg_fork.mp h3.toRun
      subst this
      exact ⟨0, z', rfl, .one g2, rfl⟩
    · cases e
      obtain ⟨k3, rfl, g1, g1h, g⟩ := rtdRunN_seq' g
      rw [rtdRun_unmk_fork.mp g1h.toRun] at g
      obtain ⟨k4, rfl, g2, g2h, g⟩ := rtdRunN_seq' g
      obtain ⟨s', g21, rfl⟩ := rtdRun_lift_fork.mp g2h.toRun
      obtain ⟨y, g22, rfl⟩ := rtdRun_lift_fork.mp g21
      obtain ⟨k5, rfl, g3, g3h, g⟩ := rtdRunN_seq' g
      have := rtdRun_xchg_fork.mp g3h.toRun
      subst this
      obtain ⟨k6, rfl, g4, g4h, g⟩ := rtdRunN_seq' g
      obtain ⟨v, hv, hpost⟩ := rtdRunN_call g4h
      obtain ⟨n, z', rfl, hc, rfl⟩ := IH (hv.mono (by omega))
      rw [rtdRep_fwd] at hpost
      have := rtdCallPost_iff.mp hpost
      rw [← rtdRep_fwd] at this
      subst this
      obtain ⟨k7, rfl, g5, g5h, g6⟩ := rtdRunN_seq' g
      have := rtdRun_xchg_fork.mp g5h.toRun
      subst this
      have := rtdRun_mk_fork.mp g6.toRun
      cases this
      have := rtdRun_xchg_fork.mp h3.toRun
      subst this
      exact ⟨n + 1, z', rfl, .cons g22 trivial hc, rfl⟩
    · exact absurd g.toRun rtdRun_fail

/-- **Counted repetition, exactly.** -/
theorem rtdRep_iff {B m z w : Tree} :
    RtdRun (rtdRep B) (fork (rtdHelpB (rtdRep B)) (fork m z)) w ↔
      ∃ n z', m = tag n ∧ RtcChain (RtdRun B) (fun _ => True) z n z' ∧
        w = fork (rtdHelpB (rtdRep B)) (fork m z') := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := rtdRun_iff_exists_runN.mp h
    exact rtdRep_elimN k hk
  · rintro ⟨n, z', rfl, h, rfl⟩
    exact rtdRep_intro h

/-! ## Supplying the helper -/

/-- Push the helper of `P`, run `P`, pop the helper. -/
def rtdTop (P : Tree) : Tree := rtdSeq (rtdPush (rtdHelpB P)) (rtdSeq P (rtdPop (rtdHelpB P)))

theorem rtdTop_iff {P x y : Tree} :
    RtdRun (rtdTop P) x y ↔ RtdRun P (fork (rtdHelpB P) x) (fork (rtdHelpB P) y) := by
  constructor
  · intro h
    obtain ⟨_, h1, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_push_iff] at h1; subst h1
    obtain ⟨_, h2, h3⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_pop_iff] at h3; subst h3
    exact h2
  · intro h
    exact (rtdRun_push_iff.mpr rfl).seq (h.seq (rtdRun_pop_iff.mpr rfl))

/-! ## The loop -/

/-- **RevCore's Janus loop as a tree**: count, step back, uncount. -/
def rtdLoop (d : Bool) (A : Tree) : Tree :=
  rtdSeq (rtdTop (rtdCnt d A))
    (rtdSeq (rtdTop (rtdRep (rtcRev A))) (rtcRev (rtdTop (rtdCnt (!d) (rtcRev A)))))

theorem rtdTop_cnt_iff {d : Bool} {A x y : Tree} :
    RtdRun (rtdTop (rtdCnt d A)) x y ↔ ∃ n z, RtcIterN (RtdRun A) d x n z ∧ y = fork (tag n) z := by
  rw [rtdTop_iff, rtdCnt_iff]
  constructor
  · rintro ⟨n, z, h, e⟩
    injection e with _ e
    exact ⟨n, z, h, e⟩
  · rintro ⟨n, z, h, rfl⟩
    exact ⟨n, z, h, rfl⟩

theorem rtdTop_rep_iff {B m z y : Tree} :
    RtdRun (rtdTop (rtdRep B)) (fork m z) y ↔
      ∃ n z', m = tag n ∧ RtcChain (RtdRun B) (fun _ => True) z n z' ∧ y = fork m z' := by
  rw [rtdTop_iff, rtdRep_iff]
  constructor
  · rintro ⟨n, z', h1, h2, e⟩
    injection e with _ e
    exact ⟨n, z', h1, h2, e⟩
  · rintro ⟨n, z', h1, h2, rfl⟩
    exact ⟨n, z', h1, h2, rfl⟩

theorem rtdRun_rev_rel {A : Tree} : ∀ u v, (fun u v => RtdRun A v u) u v ↔ RtdRun (rtcRev A) u v :=
  fun _ _ => rtdRun_rev_iff.symm

/-- **The loop, exactly.** `rtdLoop d A` maps `x` to `z` exactly when `x` carries the
start tag and iterating `A` from `x` reaches the end-tagged state `z` through
untagged states. -/
theorem rtdLoop_iff {d : Bool} {A x z : Tree} :
    RtdRun (rtdLoop d A) x z ↔ Tagged (startTag d) x ∧ ∃ n, RtcIterN (RtdRun A) d x n z := by
  have hdet : ∀ u v v', RtdRun A u v → RtdRun A u v' → v = v' :=
    fun _ _ _ h h' => (rtdRun_det h h').symm
  have hinj : ∀ u u' v, RtdRun A u v → RtdRun A u' v → u = u' :=
    fun _ _ _ h h' => (rtdRun_inj h h').symm
  constructor
  · intro h
    obtain ⟨v1, h1, h⟩ := rtdRun_seq_iff.mp h
    obtain ⟨v2, h2, h3⟩ := rtdRun_seq_iff.mp h
    obtain ⟨n, z1, ⟨hc1, ht1⟩, rfl⟩ := rtdTop_cnt_iff.mp h1
    obtain ⟨n', x1, hn, hc2, rfl⟩ := rtdTop_rep_iff.mp h2
    rw [← rtcTag_inj hn] at hc2
    have h3' := rtdRun_rev_iff.mp h3
    obtain ⟨n2, z2, ⟨hc3, ht3⟩, e⟩ := rtdTop_cnt_iff.mp h3'
    injection e with e1 e2
    rw [← rtcTag_inj e1, ← e2] at hc3
    rw [← e2] at ht3
    -- step back: `x1` is `x`
    have hc2' : RtcChain (RtdRun A) (fun _ => True) x1 n z1 :=
      hc2.reverse.mono (fun u v h => rtdRun_rev_iff.mp h) (fun _ _ => trivial)
    have hx : x = x1 := RtcChain.inj hinj hc1 hc2'
    subst hx
    -- the uncount runs the loop forwards from `x` to `z`
    have hc3' : RtcChain (RtdRun A) (Mid d) x n z :=
      hc3.reverse.mono (fun u v h => rtdRun_rev_iff.mp h) (fun _ h => mid_not.mp h)
    have hz : z1 = z := RtcChain.det hdet hc1 hc3'
    subst hz
    refine ⟨?_, n, hc1, ht1⟩
    rw [endTag_not] at ht3
    exact ht3
  · rintro ⟨hs, n, hc, ht⟩
    refine (rtdTop_cnt_iff.mpr ⟨n, z, ⟨hc, ht⟩, rfl⟩).seq <|
      (rtdTop_rep_iff.mpr ⟨n, x, rfl, ?_, rfl⟩).seq ?_
    · exact hc.reverse.mono (fun u v h => rtdRun_rev_iff.mpr h) (fun _ _ => trivial)
    · refine rtdRun_rev_iff.mpr (rtdTop_cnt_iff.mpr ⟨n, x, ⟨?_, ?_⟩, rfl⟩)
      · exact hc.reverse.mono (fun u v h => rtdRun_rev_iff.mpr h) (fun _ h => mid_not.mpr h)
      · rw [endTag_not]; exact hs

/-- The loop in the form of RevCore's `iter_iff_chain`. -/
theorem rtdLoop_iff_chain {d : Bool} {A x z : Tree} :
    RtdRun (rtdLoop d A) x z ↔
      Tagged (startTag d) x ∧ Chain (RtdRun A) (Mid d) x z ∧ Tagged (endTag d) z := by
  rw [rtdLoop_iff, rtcChain_iff_chain]
  constructor
  · rintro ⟨hs, n, hc, ht⟩; exact ⟨hs, ⟨n, hc⟩, ht⟩
  · rintro ⟨hs, ⟨n, hc⟩, ht⟩; exact ⟨hs, n, hc, ht⟩

end RevTC
end TreeCalculus

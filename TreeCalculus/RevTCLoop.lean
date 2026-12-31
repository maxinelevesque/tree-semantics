/-
# A reflective reversible tree calculus: iteration from reflection

The calculus of `RevTCCore` has no loop rule. This module builds RevCore's Janus
loop `loop d a` as a tree, by recursion through `eval`, and proves it exact
(`rtcLoop_iff`). The construction follows `RevEvalLoop` (count, step back, uncount),
but the calculus makes two parts short: a recursive program finds its own code
through a helper `(△△, △P)` kept in the data, which `eval` turns into `(△, △P)`
(push `P`) and back; and the reversal of a program is its marker flipped, so the
uncount is `rtcRev` of a count.

**Recursion.** `rtcCall` runs on `(H', y)` with `H' = (△△, △P)`, for a forward-marked
`P = (△, q)` (the cleanup marks the returned `rtcRev P` back, which needs `P` forward;
the loop construction only calls such `P`): it unmarks `H'`,
evaluates it (pushing a copy of `P`), evaluates `P` on `(H', y)`, and removes the
returned `rtcRev P` by marking it back and evaluating `H'` (which pops `P`). It does
not mention `P`, so `P` can contain it (`rtcCall_intro`, `rtcRunN_call`).

**The loop.** For a body `A` and a direction `d`:

1. `rtcCnt d A` maps `x` to `(n, z)` when the loop from `x` reaches the end-tagged
   state `z` in `n + 1` steps through untagged states (`rtcCnt_iff`); it classifies
   each state with `rtcCls d` (`rtcCls_iff`) and branches with `tri` on the flag;
2. `rtcRep (rtcRev A)` takes `n + 1` steps back from `z`, returning `(n, x)`
   (`rtcRep_iff`);
3. the reversal of the count for the reversed loop consumes `(n, x)` and returns `z`,
   checking that `x` carries the start tag.

So `rtcLoop d A` maps `x` to `z` exactly when `x` carries the start tag and the
loop runs from `x` to `z` (`rtcLoop_iff`, `rtcLoop_iff_chain`), with no leftover data
and no output where the loop fails or does not stop.

* `RtcChain`, `RtcChain.reverse`, `RtcChain.det`, `RtcChain.inj`, `rtcChain_iff_chain`
                                  counted chains
* `rtcCls`, `rtcCls_iff`          **classifying a state as end-tagged or untagged**
* `rtcHelpB`, `rtcCall`, `rtcCall_intro`, `rtcRunN_call`   **recursion through `eval`**
* `rtcCnt`, `rtcCnt_iff`          **the loop with a step count, exactly**
* `rtcRep`, `rtcRep_iff`          counted repetition
* `rtcTop`, `rtcTop_iff`          supplying the helper
* `rtcLoop`, `rtcLoop_iff`, `rtcLoop_iff_chain`   **Janus loops are trees of the
                                  calculus, exactly**

**Not proved here.** Cost: the loop runs its body about three times as often as the
Janus loop, plus the calls.
-/
import TreeCalculus.RevTCCore

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Tagged startTag endTag tag Mid Chain startTag_not endTag_not mid_not)

/-! ## Counted chains -/

/-- `RtcChain R M x n z`: `x = s₀ R s₁ R ⋯ R sₙ₊₁ = z`, with `M` on `s₁, …, sₙ`. -/
inductive RtcChain (R : Tree → Tree → Prop) (M : Tree → Prop) : Tree → Nat → Tree → Prop where
  | one {x z} : R x z → RtcChain R M x 0 z
  | cons {x y n z} : R x y → M y → RtcChain R M y n z → RtcChain R M x (n + 1) z

namespace RtcChain
variable {R R' : Tree → Tree → Prop} {M M' : Tree → Prop}

theorem snoc {x y z : Tree} {n : Nat} (h : RtcChain R M x n y) (hy : M y) (hr : R y z) :
    RtcChain R M x (n + 1) z := by
  induction h with
  | one h => exact .cons h hy (.one hr)
  | cons h hm _ ih => exact .cons h hm (ih hy hr)

theorem reverse {x z : Tree} {n : Nat} (h : RtcChain R M x n z) :
    RtcChain (fun u v => R v u) M z n x := by
  induction h with
  | one h => exact .one h
  | cons h hm _ ih => exact ih.snoc hm h

theorem mono {x z : Tree} {n : Nat} (h : RtcChain R M x n z) (hR : ∀ u v, R u v → R' u v)
    (hM : ∀ u, M u → M' u) : RtcChain R' M' x n z := by
  induction h with
  | one h => exact .one (hR _ _ h)
  | cons h hm _ ih => exact .cons (hR _ _ h) (hM _ hm) ih

theorem det (hR : ∀ u v v', R u v → R u v' → v = v') {x z z' : Tree} {n : Nat}
    (h : RtcChain R M x n z) (h' : RtcChain R M' x n z') : z = z' := by
  induction h generalizing z' with
  | one h => cases h' with | one h' => exact hR _ _ _ h h'
  | cons h _ _ ih =>
    cases h' with
    | cons h' _ hc' =>
      have := hR _ _ _ h h'
      subst this
      exact ih hc'

theorem inj (hR : ∀ u u' v, R u v → R u' v → u = u') {x x' z : Tree} {n : Nat}
    (h : RtcChain R M x n z) (h' : RtcChain R M' x' n z) : x = x' :=
  det (R := fun u v => R v u) (fun _ _ _ h1 h2 => hR _ _ _ h1 h2) h.reverse h'.reverse

end RtcChain

theorem rtcChain_iff_chain {R : Tree → Tree → Prop} {M : Tree → Prop} {x z : Tree} :
    Chain R M x z ↔ ∃ n, RtcChain R M x n z := by
  constructor
  · intro h
    induction h with
    | one h => exact ⟨0, .one h⟩
    | cons h hm _ ih => obtain ⟨n, hc⟩ := ih; exact ⟨n + 1, .cons h hm hc⟩
  · rintro ⟨n, h⟩
    induction h with
    | one h => exact .one h
    | cons h hm _ ih => exact .cons h hm ih

theorem rtcTag_inj : ∀ {m n : Nat}, tag m = tag n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
    have : tag m = tag n := by injection h
    rw [rtcTag_inj this]

/-- A run relation's chain from `x` that ends with the end tag. -/
def RtcIterN (R : Tree → Tree → Prop) (d : Bool) (x : Tree) (n : Nat) (z : Tree) : Prop :=
  RtcChain R (Mid d) x n z ∧ Tagged (endTag d) z

/-! ## Height-indexed peeling -/

theorem rtcRunN_seq' {k : Nat} {a b x z : Tree} (h : RtcRunN k (rtcSeq a b) x z) :
    ∃ k', k = k' + 1 ∧ ∃ y, RtcRunN k' a x y ∧ RtcRunN k' b y z := by
  cases k with
  | zero => exact absurd h rtcRunN_zero
  | succ k => exact ⟨k, rfl, rtcRunN_seq h⟩

theorem rtcRunN_tri' {k : Nat} {a b c x y : Tree} (h : RtcRunN k (rtcTri a b c) x y) :
    ∃ k', k = k' + 1 ∧ rtcTriRel (RtcRunN k') a b c x y := by
  cases k with
  | zero => exact absurd h rtcRunN_zero
  | succ k => exact ⟨k, rfl, rtcRunN_tri h⟩

theorem rtcRunN_eval' {k : Nat} {c x y : Tree} (h : RtcRunN k rtcEval (fork c x) y) :
    ∃ k', k = k' + 1 ∧ ∃ y₀, y = fork (rtcRev c) y₀ ∧ RtcRunN k' c x y₀ := by
  cases k with
  | zero => exact absurd h rtcRunN_zero
  | succ k => exact ⟨k, rfl, rtcRunN_eval h⟩

/-! ## Classifying a state -/

/-- `(t, (q, △△)) ↦ (t, (q, △))`: set the flag to "end". -/
def rtcSetEnd : Tree := rtcOn rtcId (rtcOn rtcId (rtcRev rtcStemP))

theorem rtcRun_setEnd {t q : Tree} :
    RtcRun rtcSetEnd (fork t (fork q (stem leaf))) (fork t (fork q leaf)) :=
  rtcRun_on_fork.mpr ⟨_, _, rtcRun_id_iff.mpr rfl,
    rtcRun_on_fork.mpr ⟨_, _, rtcRun_id_iff.mpr rfl, rtcRun_stemInv_iff.mpr rfl, rfl⟩, rfl⟩

/-- On `(△, (q, f))`: the start tag fails; the end tag sets the flag. -/
def rtcClsLeaf (d : Bool) : Tree := if d then rtcSetEnd else rtcFail

/-- On `(△△, (q, f))`, inside the stem case. -/
def rtcClsStemLeaf (d : Bool) : Tree := if d then rtcFail else rtcSetEnd

/-- On `(△u, (q, f))`: look at `u`. -/
def rtcClsStem (d : Bool) : Tree :=
  rtcSeq rtcUnmk (rtcSeq (rtcTri (rtcClsStemLeaf d) rtcId rtcId) rtcMk)

/-- On `((t, q), f)`: look at `t`. -/
def rtcClsFork (d : Bool) : Tree :=
  rtcSeq rtcAssoc (rtcSeq (rtcTri (rtcClsLeaf d) (rtcClsStem d) rtcId) rtcAssocInv)

/-- **Classify.** `y ↦ (△, y)` if `y` carries the end tag, `(△△, y)` if it carries
neither tag; no output if it carries the start tag. -/
def rtcCls (d : Bool) : Tree :=
  rtcSeq (rtcPush (stem leaf)) (rtcSeq rtcSwap (rtcSeq (rtcTri rtcId rtcId (rtcClsFork d)) rtcSwap))

/-- The flag `rtcCls` computes. -/
def rtcClsFlag (d : Bool) : Tree → Option Tree
  | leaf => some (stem leaf)
  | stem _ => some (stem leaf)
  | fork leaf _ => if d then some leaf else none
  | fork (stem leaf) _ => if d then none else some leaf
  | fork (stem (stem _)) _ => some (stem leaf)
  | fork (stem (fork _ _)) _ => some (stem leaf)
  | fork (fork _ _) _ => some (stem leaf)

theorem rtcClsFlag_spec (d : Bool) (y f : Tree) :
    rtcClsFlag d y = some f ↔
      (Tagged (endTag d) y ∧ f = leaf) ∨ (Mid d y ∧ f = stem leaf) := by
  cases d <;>
  match y with
  | leaf => simp [rtcClsFlag, Mid, Tagged, eq_comm]
  | stem _ => simp [rtcClsFlag, Mid, Tagged, eq_comm]
  | fork leaf _ => simp [rtcClsFlag, Mid, Tagged, startTag, endTag, eq_comm]
  | fork (stem leaf) _ => simp [rtcClsFlag, Mid, Tagged, startTag, endTag, eq_comm]
  | fork (stem (stem _)) _ => simp [rtcClsFlag, Mid, Tagged, startTag, endTag, eq_comm]
  | fork (stem (fork _ _)) _ => simp [rtcClsFlag, Mid, Tagged, startTag, endTag, eq_comm]
  | fork (fork _ _) _ => simp [rtcClsFlag, Mid, Tagged, startTag, endTag, eq_comm]

theorem rtcClsFlag_none (d : Bool) (y : Tree) :
    rtcClsFlag d y = none ↔ Tagged (startTag d) y := by
  cases d <;>
  match y with
  | leaf => simp [rtcClsFlag, Tagged]
  | stem _ => simp [rtcClsFlag, Tagged]
  | fork leaf _ => simp [rtcClsFlag, Tagged, startTag]
  | fork (stem leaf) _ => simp [rtcClsFlag, Tagged, startTag]
  | fork (stem (stem _)) _ => simp [rtcClsFlag, Tagged, startTag]
  | fork (stem (fork _ _)) _ => simp [rtcClsFlag, Tagged, startTag]
  | fork (fork _ _) _ => simp [rtcClsFlag, Tagged, startTag]

theorem rtcCls_of_fork {d : Bool} {t q f : Tree}
    (h : RtcRun (rtcTri (rtcClsLeaf d) (rtcClsStem d) rtcId) (fork t (fork q (stem leaf)))
      (fork t (fork q f))) :
    RtcRun (rtcCls d) (fork t q) (fork f (fork t q)) :=
  (rtcRun_push_iff.mpr rfl).seq <| (rtcRun_swap_fork.mpr rfl).seq <|
    (rtcRun_tri_fork.mpr ⟨_, _, _, rfl,
      (rtcRun_assoc_iff.mpr ⟨_, _, _, rfl, rfl⟩).seq
        (h.seq (rtcRun_assocInv_iff.mpr ⟨_, _, _, rfl, rfl⟩))⟩).seq
    (rtcRun_swap_fork.mpr rfl)

theorem rtcCls_stem_of {d : Bool} {u q f : Tree}
    (h : RtcRun (rtcTri (rtcClsStemLeaf d) rtcId rtcId) (fork u (fork q (stem leaf)))
      (fork u (fork q f))) :
    RtcRun (rtcClsStem d) (fork (stem u) (fork q (stem leaf))) (fork (stem u) (fork q f)) :=
  (rtcRun_unmk_fork.mpr rfl).seq (h.seq (rtcRun_mk_fork.mpr rfl))

/-- Every state that does not carry the start tag is classified. -/
theorem rtcCls_run {d : Bool} {y f : Tree} (hf : rtcClsFlag d y = some f) :
    RtcRun (rtcCls d) y (fork f y) := by
  have idr : ∀ x, RtcRun rtcId x x := fun x => rtcRun_id_iff.mpr rfl
  match y, d with
  | leaf, _ =>
    cases hf
    exact (rtcRun_push_iff.mpr rfl).seq <| (rtcRun_swap_fork.mpr rfl).seq <|
      (rtcRun_tri_leaf.mpr ⟨_, rfl, idr _⟩).seq (rtcRun_swap_fork.mpr rfl)
  | stem t, _ =>
    cases hf
    exact (rtcRun_push_iff.mpr rfl).seq <| (rtcRun_swap_fork.mpr rfl).seq <|
      (rtcRun_tri_stem.mpr ⟨_, _, rfl, idr _⟩).seq (rtcRun_swap_fork.mpr rfl)
  | fork leaf q, true =>
    cases hf
    exact rtcCls_of_fork (rtcRun_tri_leaf.mpr ⟨_, rfl, rtcRun_setEnd⟩)
  | fork leaf q, false => cases hf
  | fork (stem leaf) q, false =>
    cases hf
    exact rtcCls_of_fork (rtcRun_tri_stem.mpr ⟨_, _, rfl,
      rtcCls_stem_of (rtcRun_tri_leaf.mpr ⟨_, rfl, rtcRun_setEnd⟩)⟩)
  | fork (stem leaf) q, true => cases hf
  | fork (stem (stem s)) q, _ =>
    cases hf
    exact rtcCls_of_fork (rtcRun_tri_stem.mpr ⟨_, _, rfl,
      rtcCls_stem_of (rtcRun_tri_stem.mpr ⟨_, _, rfl, idr _⟩)⟩)
  | fork (stem (fork s s')) q, _ =>
    cases hf
    exact rtcCls_of_fork (rtcRun_tri_stem.mpr ⟨_, _, rfl,
      rtcCls_stem_of (rtcRun_tri_fork.mpr ⟨_, _, _, rfl, idr _⟩)⟩)
  | fork (fork a b) q, _ =>
    cases hf
    exact rtcCls_of_fork (rtcRun_tri_fork.mpr ⟨_, _, _, rfl, idr _⟩)

/-- States carrying the start tag are not classified. -/
theorem rtcCls_none {d : Bool} {y w : Tree} (hy : Tagged (startTag d) y) :
    ¬ RtcRun (rtcCls d) y w := by
  intro h
  obtain ⟨_, h0, h⟩ := rtcRun_seq_iff.mp h
  rw [rtcRun_push_iff] at h0; subst h0
  obtain ⟨_, h1, h⟩ := rtcRun_seq_iff.mp h
  rw [rtcRun_swap_fork] at h1; subst h1
  obtain ⟨_, h2, -⟩ := rtcRun_seq_iff.mp h
  match y, d, hy with
  | fork leaf q, false, _ =>
    obtain ⟨_, _, _, -, h2⟩ := rtcRun_tri_fork.mp h2
    obtain ⟨_, g0, g⟩ := rtcRun_seq_iff.mp h2
    rw [rtcRun_assoc_iff] at g0
    obtain ⟨_, _, _, e, rfl⟩ := g0
    cases e
    obtain ⟨_, g1, -⟩ := rtcRun_seq_iff.mp g
    obtain ⟨_, -, g1⟩ := rtcRun_tri_leaf.mp g1
    exact rtcRun_fail g1
  | fork (stem leaf) q, true, _ =>
    obtain ⟨_, _, _, -, h2⟩ := rtcRun_tri_fork.mp h2
    obtain ⟨_, g0, g⟩ := rtcRun_seq_iff.mp h2
    rw [rtcRun_assoc_iff] at g0
    obtain ⟨_, _, _, e, rfl⟩ := g0
    cases e
    obtain ⟨_, g1, -⟩ := rtcRun_seq_iff.mp g
    obtain ⟨_, _, -, g1⟩ := rtcRun_tri_stem.mp g1
    obtain ⟨_, k0, k⟩ := rtcRun_seq_iff.mp g1
    rw [rtcRun_unmk_fork] at k0; subst k0
    obtain ⟨_, k1, -⟩ := rtcRun_seq_iff.mp k
    obtain ⟨_, -, k1⟩ := rtcRun_tri_leaf.mp k1
    exact rtcRun_fail k1

/-- **Classification, exactly.** -/
theorem rtcCls_iff {d : Bool} {y w : Tree} :
    RtcRun (rtcCls d) y w ↔
      (Tagged (endTag d) y ∧ w = fork leaf y) ∨ (Mid d y ∧ w = fork (stem leaf) y) := by
  constructor
  · intro h
    cases hf : rtcClsFlag d y with
    | none => exact absurd h (rtcCls_none ((rtcClsFlag_none d y).mp hf))
    | some f =>
      have := rtcRun_det (rtcCls_run hf) h
      subst this
      rcases (rtcClsFlag_spec d y f).mp hf with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact .inl ⟨h1, rfl⟩
      · exact .inr ⟨h1, rfl⟩
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact rtcCls_run ((rtcClsFlag_spec d y _).mpr (.inl ⟨h1, rfl⟩))
    · exact rtcCls_run ((rtcClsFlag_spec d y _).mpr (.inr ⟨h1, rfl⟩))

/-! ## Recursion through `eval` -/

/-- The helper for `P`, as it sits in the data: `(△△, △P)`, the reversal of "push
`P`". -/
def rtcHelpB (P : Tree) : Tree := rtcRev (rtcPush P)

theorem rtcHelpB_eq (P : Tree) : rtcHelpB P = fork (stem leaf) (stem P) := rfl

/-- `(H', y) ↦ (P, (H', y))`. -/
def rtcCallPre : Tree := rtcSeq (rtcOn rtcUnmk rtcId) (rtcSeq rtcEval rtcXchg)

/-- `(rtcRev P, (H', z)) ↦ (H', z)`. -/
def rtcCallPost : Tree :=
  rtcSeq rtcXchg (rtcSeq (rtcOn rtcId (rtcOn rtcUnmk rtcId)) (rtcSeq rtcEval (rtcOn rtcMk rtcId)))

/-- **The call.** On `(H', y)` with `H' = rtcHelpB P` for a forward-marked `P = (△, q)`,
run `P` on `(H', y)`. -/
def rtcCall : Tree := rtcSeq rtcCallPre (rtcSeq rtcEval rtcCallPost)

theorem rtcCallPre_iff {P y w : Tree} :
    RtcRun rtcCallPre (fork (rtcHelpB P) y) w ↔ w = fork P (fork (rtcHelpB P) y) := by
  have hrun : RtcRun rtcCallPre (fork (rtcHelpB P) y) (fork P (fork (rtcHelpB P) y)) :=
    (rtcRun_on_fork.mpr ⟨_, _, rtcRun_unmk_fork.mpr rfl, rtcRun_id_iff.mpr rfl, rfl⟩).seq <|
      (rtcRun_eval_fork_iff.mpr ⟨_, rfl, rtcRun_push_iff.mpr rfl⟩).seq
      (rtcRun_xchg_fork.mpr rfl)
  exact ⟨fun h => rtcRun_det hrun h, fun h => h ▸ hrun⟩

theorem rtcCallPost_run {q z : Tree} :
    RtcRun rtcCallPost (fork (rtcRev (fork leaf q)) (fork (rtcHelpB (fork leaf q)) z))
      (fork (rtcHelpB (fork leaf q)) z) :=
  (rtcRun_xchg_fork.mpr rfl).seq <|
    (rtcRun_on_fork.mpr ⟨_, _, rtcRun_id_iff.mpr rfl,
      rtcRun_on_fork.mpr ⟨_, _, rtcRun_unmk_fork.mpr rfl, rtcRun_id_iff.mpr rfl, rfl⟩, rfl⟩).seq <|
    (rtcRun_eval_fork_iff.mpr ⟨_, rfl, rtcRun_pop_iff.mpr rfl⟩).seq
    (rtcRun_on_fork.mpr ⟨_, _, rtcRun_mk_fork.mpr rfl, rtcRun_id_iff.mpr rfl, rfl⟩)

theorem rtcCallPost_iff {q z w : Tree} :
    RtcRun rtcCallPost (fork (rtcRev (fork leaf q)) (fork (rtcHelpB (fork leaf q)) z)) w ↔
      w = fork (rtcHelpB (fork leaf q)) z :=
  ⟨fun h => rtcRun_det rtcCallPost_run h, fun h => by subst h; exact rtcCallPost_run⟩

/-- A run of `P` gives a run of the call. -/
theorem rtcCall_intro {q y z : Tree}
    (h : RtcRun (fork leaf q) (fork (rtcHelpB (fork leaf q)) y) (fork (rtcHelpB (fork leaf q)) z)) :
    RtcRun rtcCall (fork (rtcHelpB (fork leaf q)) y) (fork (rtcHelpB (fork leaf q)) z) :=
  (rtcCallPre_iff.mpr rfl).seq <|
    (rtcRun_eval_fork_iff.mpr ⟨_, rfl, h⟩).seq rtcCallPost_run

/-- **The call at a height**: it runs `P` lower down, then the clean-up. -/
theorem rtcRunN_call {k : Nat} {P y w : Tree} (h : RtcRunN k rtcCall (fork (rtcHelpB P) y) w) :
    ∃ v, RtcRunN k P (fork (rtcHelpB P) y) v ∧ RtcRun rtcCallPost (fork (rtcRev P) v) w := by
  obtain ⟨k1, rfl, s, h1, h2⟩ := rtcRunN_seq' h
  have := rtcCallPre_iff.mp h1.toRun
  subst this
  obtain ⟨k2, rfl, s', h3, h4⟩ := rtcRunN_seq' h2
  obtain ⟨k3, rfl, v, rfl, h5⟩ := rtcRunN_eval' h3
  exact ⟨v, h5.mono (by omega), h4.toRun⟩

/-- Act on the right part: `(H', s) ↦ (H', X s)`. -/
def rtcLift (X : Tree) : Tree := rtcOn rtcId X

@[simp] theorem rtcRun_lift_fork {X h s w : Tree} :
    RtcRun (rtcLift X) (fork h s) w ↔ ∃ s', RtcRun X s s' ∧ w = fork h s' := by
  rw [rtcLift, rtcRun_on_fork]
  constructor
  · rintro ⟨_, s', e, h2, rfl⟩; rw [rtcRun_id_iff] at e; subst e; exact ⟨s', h2, rfl⟩
  · rintro ⟨s', h2, rfl⟩; exact ⟨_, _, rtcRun_id_iff.mpr rfl, h2, rfl⟩

/-! ## Counting -/

/-- The recursive branch of the count: `(△△, (H', y)) ↦ (△n, (H', z))` where the call
gives `(H', (n, z))`. -/
def rtcCntMid : Tree :=
  rtcSeq rtcUnmk (rtcSeq (rtcPop leaf) (rtcSeq rtcCall (rtcSeq rtcXchg rtcMk)))

/-- **The count**, on `(H', x)` with `H'` its own helper: run `A`, classify, and stop
with `0` at the end tag or call itself and add one. -/
def rtcCnt (d : Bool) (A : Tree) : Tree :=
  rtcSeq (rtcLift A) (rtcSeq (rtcLift (rtcCls d))
    (rtcSeq rtcXchg (rtcSeq (rtcTri rtcId rtcCntMid rtcFail) rtcXchg)))

theorem rtcCnt_fwd (d : Bool) (A : Tree) : rtcCnt d A = fork leaf (fork (stem (rtcLift A))
    (rtcSeq (rtcLift (rtcCls d)) (rtcSeq rtcXchg (rtcSeq (rtcTri rtcId rtcCntMid rtcFail) rtcXchg)))) :=
  rfl

theorem rtcCnt_intro {d : Bool} {A x z : Tree} {n : Nat}
    (h : RtcIterN (RtcRun A) d x n z) :
    RtcRun (rtcCnt d A) (fork (rtcHelpB (rtcCnt d A)) x)
      (fork (rtcHelpB (rtcCnt d A)) (fork (tag n) z)) := by
  obtain ⟨hc, ht⟩ := h
  induction hc with
  | @one x z hr =>
    exact (rtcRun_lift_fork.mpr ⟨_, hr, rfl⟩).seq <|
      (rtcRun_lift_fork.mpr ⟨_, rtcCls_iff.mpr (.inl ⟨ht, rfl⟩), rfl⟩).seq <|
      (rtcRun_xchg_fork.mpr rfl).seq <|
      (rtcRun_tri_leaf.mpr ⟨_, rfl, rtcRun_id_iff.mpr rfl⟩).seq (rtcRun_xchg_fork.mpr rfl)
  | @cons x y n z hr hm _ ih =>
    rw [rtcCnt_fwd] at ih ⊢
    refine (rtcRun_lift_fork.mpr ⟨_, hr, rfl⟩).seq <|
      (rtcRun_lift_fork.mpr ⟨_, rtcCls_iff.mpr (.inr ⟨hm, rfl⟩), rfl⟩).seq <|
      (rtcRun_xchg_fork.mpr rfl).seq <|
      (rtcRun_tri_stem.mpr ⟨_, _, rfl, ?_⟩).seq (rtcRun_xchg_fork.mpr rfl)
    exact (rtcRun_unmk_fork.mpr rfl).seq <| (rtcRun_pop_iff.mpr rfl).seq <|
      (rtcCall_intro (ih ht)).seq <| (rtcRun_xchg_fork.mpr rfl).seq (rtcRun_mk_fork.mpr rfl)

theorem rtcCnt_elimN {d : Bool} {A : Tree} :
    ∀ (k : Nat) {x w : Tree}, RtcRunN k (rtcCnt d A) (fork (rtcHelpB (rtcCnt d A)) x) w →
      ∃ n z, RtcIterN (RtcRun A) d x n z ∧ w = fork (rtcHelpB (rtcCnt d A)) (fork (tag n) z)
  | 0, _, _, h => absurd h rtcRunN_zero
  | k + 1, x, w, h => by
    have IH : ∀ {x w : Tree}, RtcRunN k (rtcCnt d A) (fork (rtcHelpB (rtcCnt d A)) x) w →
        ∃ n z, RtcIterN (RtcRun A) d x n z ∧ w = fork (rtcHelpB (rtcCnt d A)) (fork (tag n) z) :=
      fun h => rtcCnt_elimN k h
    obtain ⟨s1, h1, h⟩ := rtcRunN_seq h
    obtain ⟨y, hA, rfl⟩ := rtcRun_lift_fork.mp h1.toRun
    obtain ⟨k1, rfl, s2, h2, h⟩ := rtcRunN_seq' h
    obtain ⟨fy, hc, rfl⟩ := rtcRun_lift_fork.mp h2.toRun
    obtain ⟨k2, rfl, s3, h3, h⟩ := rtcRunN_seq' h
    rcases rtcCls_iff.mp hc with ⟨hend, rfl⟩ | ⟨hmid, rfl⟩
    · replace h3 := h3.toRun; rw [rtcRun_xchg_fork] at h3; subst h3
      obtain ⟨k3, rfl, s4, h4, h5⟩ := rtcRunN_seq' h
      obtain ⟨k4, rfl, hb⟩ := rtcRunN_tri' h4
      rcases hb with ⟨_, r', -, rfl, g⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩
      · have := rtcRun_id_iff.mp g.toRun
        cases this
        have := rtcRun_xchg_fork.mp h5.toRun
        subst this
        exact ⟨0, y, ⟨.one hA, hend⟩, rfl⟩
      · cases e
      · cases e
    · replace h3 := h3.toRun; rw [rtcRun_xchg_fork] at h3; subst h3
      obtain ⟨k3, rfl, s4, h4, h5⟩ := rtcRunN_seq' h
      obtain ⟨k4, rfl, hb⟩ := rtcRunN_tri' h4
      rcases hb with ⟨_, _, e, -⟩ | ⟨_, _, t', r', -, rfl, g⟩ | ⟨_, _, _, _, _, _, e, -⟩
      · cases e
      · obtain ⟨k5, rfl, g1, g1h, g⟩ := rtcRunN_seq' g
        rw [rtcRun_unmk_fork.mp g1h.toRun] at g
        obtain ⟨k6, rfl, g2, g2h, g⟩ := rtcRunN_seq' g
        have e2 := rtcRun_pop_iff.mp g2h.toRun
        cases e2
        obtain ⟨k7, rfl, g3, g3h, g⟩ := rtcRunN_seq' g
        obtain ⟨v, hv, hpost⟩ := rtcRunN_call g3h
        obtain ⟨n, z, hiter, rfl⟩ := IH (hv.mono (by omega))
        rw [rtcCnt_fwd] at hpost
        have := rtcCallPost_iff.mp hpost
        rw [← rtcCnt_fwd] at this
        subst this
        obtain ⟨k8, rfl, g4, g4h, g5⟩ := rtcRunN_seq' g
        have := rtcRun_xchg_fork.mp g4h.toRun
        subst this
        have := rtcRun_mk_fork.mp g5.toRun
        cases this
        have := rtcRun_xchg_fork.mp h5.toRun
        subst this
        exact ⟨n + 1, z, ⟨.cons hA hmid hiter.1, hiter.2⟩, rfl⟩
      · cases e

/-- **The count, exactly.** On `(H', x)`, where `H'` is the helper of the count itself,
the output is `(H', (n, z))` exactly when the loop from `x` reaches the end-tagged
state `z` in `n + 1` steps through untagged states. -/
theorem rtcCnt_iff {d : Bool} {A x w : Tree} :
    RtcRun (rtcCnt d A) (fork (rtcHelpB (rtcCnt d A)) x) w ↔
      ∃ n z, RtcIterN (RtcRun A) d x n z ∧ w = fork (rtcHelpB (rtcCnt d A)) (fork (tag n) z) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := rtcRun_iff_exists_runN.mp h
    exact rtcCnt_elimN k hk
  · rintro ⟨n, z, h, rfl⟩
    exact rtcCnt_intro h

/-! ## Counted repetition -/

/-- The recursive branch: `(△m, (H', z)) ↦ (△m, (H', z'))` where `B` runs once and the
call runs `B` another `m + 1` times. -/
def rtcRepStep (B : Tree) : Tree :=
  rtcSeq rtcUnmk (rtcSeq (rtcLift (rtcLift B)) (rtcSeq rtcXchg (rtcSeq rtcCall (rtcSeq rtcXchg rtcMk))))

/-- **Counted repetition**, on `(H', (n, z))`: run `B` `n + 1` times on `z`. -/
def rtcRep (B : Tree) : Tree :=
  rtcSeq rtcXchg (rtcSeq (rtcTri (rtcLift (rtcLift B)) (rtcRepStep B) rtcFail) rtcXchg)

theorem rtcRep_fwd (B : Tree) : rtcRep B = fork leaf (fork (stem rtcXchg)
    (rtcSeq (rtcTri (rtcLift (rtcLift B)) (rtcRepStep B) rtcFail) rtcXchg)) := rfl

theorem rtcRep_intro {B z z' : Tree} {n : Nat}
    (h : RtcChain (RtcRun B) (fun _ => True) z n z') :
    RtcRun (rtcRep B) (fork (rtcHelpB (rtcRep B)) (fork (tag n) z))
      (fork (rtcHelpB (rtcRep B)) (fork (tag n) z')) := by
  induction h with
  | one hr =>
    exact (rtcRun_xchg_fork.mpr rfl).seq <|
      (rtcRun_tri_leaf.mpr ⟨_, rfl, rtcRun_lift_fork.mpr ⟨_, rtcRun_lift_fork.mpr ⟨_, hr, rfl⟩, rfl⟩⟩).seq
      (rtcRun_xchg_fork.mpr rfl)
  | @cons z y n z' hr _ _ ih =>
    rw [rtcRep_fwd] at ih ⊢
    refine (rtcRun_xchg_fork.mpr rfl).seq <|
      (rtcRun_tri_stem.mpr ⟨_, _, rfl, ?_⟩).seq (rtcRun_xchg_fork.mpr rfl)
    exact (rtcRun_unmk_fork.mpr rfl).seq <|
      (rtcRun_lift_fork.mpr ⟨_, rtcRun_lift_fork.mpr ⟨_, hr, rfl⟩, rfl⟩).seq <|
      (rtcRun_xchg_fork.mpr rfl).seq <| (rtcCall_intro ih).seq <|
      (rtcRun_xchg_fork.mpr rfl).seq (rtcRun_mk_fork.mpr rfl)

theorem rtcRep_elimN {B : Tree} :
    ∀ (k : Nat) {m z w : Tree}, RtcRunN k (rtcRep B) (fork (rtcHelpB (rtcRep B)) (fork m z)) w →
      ∃ n z', m = tag n ∧ RtcChain (RtcRun B) (fun _ => True) z n z' ∧
        w = fork (rtcHelpB (rtcRep B)) (fork m z')
  | 0, _, _, _, h => absurd h rtcRunN_zero
  | k + 1, m, z, w, h => by
    have IH : ∀ {m z w : Tree}, RtcRunN k (rtcRep B) (fork (rtcHelpB (rtcRep B)) (fork m z)) w →
        ∃ n z', m = tag n ∧ RtcChain (RtcRun B) (fun _ => True) z n z' ∧
          w = fork (rtcHelpB (rtcRep B)) (fork m z') :=
      fun h => rtcRep_elimN k h
    obtain ⟨s1, h1, h⟩ := rtcRunN_seq h
    have := rtcRun_xchg_fork.mp h1.toRun
    subst this
    obtain ⟨k1, rfl, s2, h2, h3⟩ := rtcRunN_seq' h
    obtain ⟨k2, rfl, hb⟩ := rtcRunN_tri' h2
    rcases hb with ⟨r, r', e, rfl, g⟩ | ⟨t, r, t', r', e, rfl, g⟩ | ⟨_, _, _, _, _, _, -, -, g⟩
    · cases e
      obtain ⟨s', g1, e'⟩ := rtcRun_lift_fork.mp g.toRun
      obtain ⟨z', g2, rfl⟩ := rtcRun_lift_fork.mp g1
      cases e'
      have := rtcRun_xchg_fork.mp h3.toRun
      subst this
      exact ⟨0, z', rfl, .one g2, rfl⟩
    · cases e
      obtain ⟨k3, rfl, g1, g1h, g⟩ := rtcRunN_seq' g
      rw [rtcRun_unmk_fork.mp g1h.toRun] at g
      obtain ⟨k4, rfl, g2, g2h, g⟩ := rtcRunN_seq' g
      obtain ⟨s', g21, rfl⟩ := rtcRun_lift_fork.mp g2h.toRun
      obtain ⟨y, g22, rfl⟩ := rtcRun_lift_fork.mp g21
      obtain ⟨k5, rfl, g3, g3h, g⟩ := rtcRunN_seq' g
      have := rtcRun_xchg_fork.mp g3h.toRun
      subst this
      obtain ⟨k6, rfl, g4, g4h, g⟩ := rtcRunN_seq' g
      obtain ⟨v, hv, hpost⟩ := rtcRunN_call g4h
      obtain ⟨n, z', rfl, hc, rfl⟩ := IH (hv.mono (by omega))
      rw [rtcRep_fwd] at hpost
      have := rtcCallPost_iff.mp hpost
      rw [← rtcRep_fwd] at this
      subst this
      obtain ⟨k7, rfl, g5, g5h, g6⟩ := rtcRunN_seq' g
      have := rtcRun_xchg_fork.mp g5h.toRun
      subst this
      have := rtcRun_mk_fork.mp g6.toRun
      cases this
      have := rtcRun_xchg_fork.mp h3.toRun
      subst this
      exact ⟨n + 1, z', rfl, .cons g22 trivial hc, rfl⟩
    · exact absurd g.toRun rtcRun_fail

/-- **Counted repetition, exactly.** -/
theorem rtcRep_iff {B m z w : Tree} :
    RtcRun (rtcRep B) (fork (rtcHelpB (rtcRep B)) (fork m z)) w ↔
      ∃ n z', m = tag n ∧ RtcChain (RtcRun B) (fun _ => True) z n z' ∧
        w = fork (rtcHelpB (rtcRep B)) (fork m z') := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := rtcRun_iff_exists_runN.mp h
    exact rtcRep_elimN k hk
  · rintro ⟨n, z', rfl, h, rfl⟩
    exact rtcRep_intro h

/-! ## Supplying the helper -/

/-- Push the helper of `P`, run `P`, pop the helper. -/
def rtcTop (P : Tree) : Tree := rtcSeq (rtcPush (rtcHelpB P)) (rtcSeq P (rtcPop (rtcHelpB P)))

theorem rtcTop_iff {P x y : Tree} :
    RtcRun (rtcTop P) x y ↔ RtcRun P (fork (rtcHelpB P) x) (fork (rtcHelpB P) y) := by
  constructor
  · intro h
    obtain ⟨_, h1, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h1; subst h1
    obtain ⟨_, h2, h3⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_pop_iff] at h3; subst h3
    exact h2
  · intro h
    exact (rtcRun_push_iff.mpr rfl).seq (h.seq (rtcRun_pop_iff.mpr rfl))

/-! ## The loop -/

/-- **RevCore's Janus loop as a tree**: count, step back, uncount. -/
def rtcLoop (d : Bool) (A : Tree) : Tree :=
  rtcSeq (rtcTop (rtcCnt d A))
    (rtcSeq (rtcTop (rtcRep (rtcRev A))) (rtcRev (rtcTop (rtcCnt (!d) (rtcRev A)))))

theorem rtcTop_cnt_iff {d : Bool} {A x y : Tree} :
    RtcRun (rtcTop (rtcCnt d A)) x y ↔ ∃ n z, RtcIterN (RtcRun A) d x n z ∧ y = fork (tag n) z := by
  rw [rtcTop_iff, rtcCnt_iff]
  constructor
  · rintro ⟨n, z, h, e⟩
    injection e with _ e
    exact ⟨n, z, h, e⟩
  · rintro ⟨n, z, h, rfl⟩
    exact ⟨n, z, h, rfl⟩

theorem rtcTop_rep_iff {B m z y : Tree} :
    RtcRun (rtcTop (rtcRep B)) (fork m z) y ↔
      ∃ n z', m = tag n ∧ RtcChain (RtcRun B) (fun _ => True) z n z' ∧ y = fork m z' := by
  rw [rtcTop_iff, rtcRep_iff]
  constructor
  · rintro ⟨n, z', h1, h2, e⟩
    injection e with _ e
    exact ⟨n, z', h1, h2, e⟩
  · rintro ⟨n, z', h1, h2, rfl⟩
    exact ⟨n, z', h1, h2, rfl⟩

theorem rtcRun_rev_rel {A : Tree} : ∀ u v, (fun u v => RtcRun A v u) u v ↔ RtcRun (rtcRev A) u v :=
  fun _ _ => rtcRun_rev_iff.symm

/-- **The loop, exactly.** `rtcLoop d A` maps `x` to `z` exactly when `x` carries the
start tag and iterating `A` from `x` reaches the end-tagged state `z` through
untagged states. -/
theorem rtcLoop_iff {d : Bool} {A x z : Tree} :
    RtcRun (rtcLoop d A) x z ↔ Tagged (startTag d) x ∧ ∃ n, RtcIterN (RtcRun A) d x n z := by
  have hdet : ∀ u v v', RtcRun A u v → RtcRun A u v' → v = v' :=
    fun _ _ _ h h' => (rtcRun_det h h').symm
  have hinj : ∀ u u' v, RtcRun A u v → RtcRun A u' v → u = u' :=
    fun _ _ _ h h' => (rtcRun_inj h h').symm
  constructor
  · intro h
    obtain ⟨v1, h1, h⟩ := rtcRun_seq_iff.mp h
    obtain ⟨v2, h2, h3⟩ := rtcRun_seq_iff.mp h
    obtain ⟨n, z1, ⟨hc1, ht1⟩, rfl⟩ := rtcTop_cnt_iff.mp h1
    obtain ⟨n', x1, hn, hc2, rfl⟩ := rtcTop_rep_iff.mp h2
    rw [← rtcTag_inj hn] at hc2
    have h3' := rtcRun_rev_iff.mp h3
    obtain ⟨n2, z2, ⟨hc3, ht3⟩, e⟩ := rtcTop_cnt_iff.mp h3'
    injection e with e1 e2
    rw [← rtcTag_inj e1, ← e2] at hc3
    rw [← e2] at ht3
    -- step back: `x1` is `x`
    have hc2' : RtcChain (RtcRun A) (fun _ => True) x1 n z1 :=
      hc2.reverse.mono (fun u v h => rtcRun_rev_iff.mp h) (fun _ _ => trivial)
    have hx : x = x1 := RtcChain.inj hinj hc1 hc2'
    subst hx
    -- the uncount runs the loop forwards from `x` to `z`
    have hc3' : RtcChain (RtcRun A) (Mid d) x n z :=
      hc3.reverse.mono (fun u v h => rtcRun_rev_iff.mp h) (fun _ h => mid_not.mp h)
    have hz : z1 = z := RtcChain.det hdet hc1 hc3'
    subst hz
    refine ⟨?_, n, hc1, ht1⟩
    rw [endTag_not] at ht3
    exact ht3
  · rintro ⟨hs, n, hc, ht⟩
    refine (rtcTop_cnt_iff.mpr ⟨n, z, ⟨hc, ht⟩, rfl⟩).seq <|
      (rtcTop_rep_iff.mpr ⟨n, x, rfl, ?_, rfl⟩).seq ?_
    · exact hc.reverse.mono (fun u v h => rtcRun_rev_iff.mpr h) (fun _ _ => trivial)
    · refine rtcRun_rev_iff.mpr (rtcTop_cnt_iff.mpr ⟨n, x, ⟨?_, ?_⟩, rfl⟩)
      · exact hc.reverse.mono (fun u v h => rtcRun_rev_iff.mpr h) (fun _ h => mid_not.mpr h)
      · rw [endTag_not]; exact hs

/-- The loop in the form of RevCore's `iter_iff_chain`. -/
theorem rtcLoop_iff_chain {d : Bool} {A x z : Tree} :
    RtcRun (rtcLoop d A) x z ↔
      Tagged (startTag d) x ∧ Chain (RtcRun A) (Mid d) x z ∧ Tagged (endTag d) z := by
  rw [rtcLoop_iff, rtcChain_iff_chain]
  constructor
  · rintro ⟨hs, n, hc, ht⟩; exact ⟨hs, ⟨n, hc⟩, ht⟩
  · rintro ⟨hs, ⟨n, hc⟩, ht⟩; exact ⟨hs, n, hc, ht⟩

end RevTC
end TreeCalculus

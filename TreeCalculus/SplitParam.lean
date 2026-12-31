/-
# Parametricity across splits of any depth

`SealingSplit` proves parametricity within one leaf of the splitting walker
(`split_free_inst`), and across a split only for one hole of type `nat` and the
literal two-leaf tree (`split_free_depth_one`). Here the split tree is
arbitrary: any number of holes, of either type, split to any depth. A leaf `L`
refines each hole `v` to a pattern `L.pat v` (for a natural, `succ^j zero` or
`succ^j n'` with `n'` a fresh hole), and a filling takes `L` when each hole's
filling is an instance of its pattern. Two fillings take the same leaf exactly
when they have the same constructor at every node of those patterns
(`AgreeAt`), and a relation `G` agrees to the depth of a leaf (`AgreesWith`)
when every pair it relates does. For such a `G`, related fillings take the same
leaf and run at its count, and the two results are the leaf's result filled
with corresponding subtrees of related trees (`Desc G`, which generalizes
`succRel G`: `succRel_desc` embeds the one in the other, and `Desc G` is in
general larger).

* `ctor`, `AgreeAt`, `agreeAt_fill`        the same constructor at every node of a refinement
                                           (where both trees have it); instances of a refinement
                                           agree at it
* `Desc`, `desc_fill`, `succRel_desc`      corresponding subtrees of related trees, which
                                           generalize `succRel`
* `SLeaf.pat`, `runS_agree`                the refinement a leaf makes of a hole, and the
                                           induction: a typed filling that agrees with an instance
                                           of a leaf at its refinements is an instance too, with
                                           corresponding subtrees at the leaf's holes
* `split_free`                             **parametricity across a split of any depth**: a
                                           filling `G`-related to an instance of a leaf, and agreeing
                                           with it at the leaf's refinements, takes that leaf and no
                                           other; both run at the leaf's count, to its result filled
                                           with `Desc G`-related trees
* `SLeaf.Inst.agree`, `same_branch_iff`    **agreement is exactly what is needed**: a typed
                                           filling takes the leaf another takes if and only if they
                                           agree at its refinements
* `AgreesWith`, `split_free_rel`           **the form for relations**: if `G` agrees to the depth
                                           of every leaf, `G`-related typed fillings take one leaf,
                                           and the conclusion of `split_free` holds
* `respectsSplit_agreesWith`               `RespectsSplit` is agreement to the depth of the two
                                           depth-one branches
* `AgreeTo`, `agreeTo_dnat`, `NatShape`, `agreeAt_of_agreeTo`   agreement of naturals to a depth
                                           `d`; `d` and `d + 1` agree to depth `d`, not `d + 1`; on
                                           naturals, agreement to a natural refinement's depth is
                                           agreement at it
* `split_agree_needed_two`, `split_agree_needed_three`   **one level less is not enough**:
                                           `λh. h △ △` splits to depth 2 and `λh. h △ △ △` to depth
                                           3; relating `d` to `d + 1` (`d = 1, 2`) the conclusion
                                           fails, as `split_agree_needed` shows for `d = 0`

Not proved here. The examples that one level less fails are for `d = 1` and
`d = 2`, each split tree computed by `decide`; there is no family for every `d`.
That agreement is needed in general is `same_branch_iff`. In both examples the
two counts are equal: what fails is the skeleton and the branch, not the cost.
`AgreesWith` quantifies over every pair `G` relates, at every leaf; `split_free`
asks agreement only of the two fillings, at the leaf the first takes.
`agreeAt_of_agreeTo` is stated for natural refinements (`NatShape`); that the
walker refines holes of type `nat` only to natural shapes is not proved, though
it holds in the examples. The answers of calls, which `SplitCalls` splits, are
not covered: parametricity across a split of an answer is not proved, and the
free theorems for hypotheses of function type (`EvalN.free`, `EvalA.free`) are
not combined with splitting.
-/
import TreeCalculus.SealingSplit

namespace TreeCalculus
namespace Tree

open HTree

/-! ## Agreement at a refinement -/

/-- The constructor of a tree: `0` for `△`, `1` for a stem, `2` for a fork. -/
def ctor : Tree → Nat
  | .leaf => 0
  | .stem _ => 1
  | .fork _ _ => 2

/-- The child of a stem (`△` otherwise). -/
def kidS : Tree → Tree
  | .stem u => u
  | _ => .leaf

/-- The left child of a fork (`△` otherwise). -/
def kidL : Tree → Tree
  | .fork u _ => u
  | _ => .leaf

/-- The right child of a fork (`△` otherwise). -/
def kidR : Tree → Tree
  | .fork _ w => w
  | _ => .leaf

/-- `t` and `t'` have the same constructor at every node of the refinement `P`
that is not a hole, recursively: at the root, and below it wherever both have
the children `P` names. -/
def AgreeAt : HTree Nat → Tree → Tree → Prop
  | .hole _, _, _ => True
  | .leaf, t, t' => ctor t = ctor t'
  | .stem p, t, t' => ctor t = ctor t' ∧ AgreeAt p (kidS t) (kidS t')
  | .fork p q, t, t' => ctor t = ctor t' ∧ AgreeAt p (kidL t) (kidL t') ∧ AgreeAt q (kidR t) (kidR t')

/-- Two instances of one refinement agree at it. -/
theorem agreeAt_fill (τ τ' : Nat → Tree) : ∀ P : HTree Nat, AgreeAt P (fill τ P) (fill τ' P)
  | .hole _ => trivial
  | .leaf => rfl
  | .stem p => ⟨rfl, agreeAt_fill τ τ' p⟩
  | .fork p q => ⟨rfl, agreeAt_fill τ τ' p, agreeAt_fill τ τ' q⟩

/-- Agreement at a refinement built on a pattern `P` passes to the holes of `P`,
when the second tree is an instance of `P`. -/
theorem agreeAt_bind {ρ : Nat → HTree Nat} {τ τ0 : Nat → Tree} :
    ∀ {P : HTree Nat}, AgreeAt (bind ρ P) (fill τ (bind ρ P)) (fill τ0 P) →
      ∀ i ∈ holes P, AgreeAt (ρ i) (fill τ (ρ i)) (τ0 i)
  | .hole _, h, i, hi => by
    simp only [holes, List.mem_singleton] at hi; subst hi; exact h
  | .leaf, _, i, hi => by simp [holes] at hi
  | .stem p, h, i, hi => agreeAt_bind (P := p) h.2 i hi
  | .fork p q, h, i, hi => by
    simp only [holes, List.mem_append] at hi
    rcases hi with hi | hi
    · exact agreeAt_bind (P := p) h.2.1 i hi
    · exact agreeAt_bind (P := q) h.2.2 i hi

/-- **Two patterns of a signature are told apart by agreement**: if a tree of the
first pattern's shape agrees, at a refinement built on it, with an instance of
the second, the patterns are the same. -/
theorem sig_agree_eq {T : HTy} {p p' : Pat} (hp : p ∈ T.sig) (hp' : p' ∈ T.sig)
    {ρ : Nat → HTree Nat} {τ τ0 : Nat → Tree}
    (h : AgreeAt (bind ρ p.shape) (fill τ (bind ρ p.shape)) (fill τ0 p'.shape)) : p = p' := by
  cases T <;> simp only [HTy.sig, List.mem_cons, List.not_mem_nil, or_false] at hp hp' <;>
    rcases hp with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;>
    simp_all [AgreeAt, HTree.bind, fill, ctor]

/-! ## Corresponding subtrees -/

/-- Corresponding subtrees of trees related by `G`: `G`-related pairs, and the
children at the same place of a pair already reached. -/
inductive Desc (G : Tree → Tree → Prop) : Tree → Tree → Prop where
  | base {t t'} : G t t' → Desc G t t'
  | stem {u u'} : Desc G (.stem u) (.stem u') → Desc G u u'
  | left {u w u' w'} : Desc G (.fork u w) (.fork u' w') → Desc G u u'
  | right {u w u' w'} : Desc G (.fork u w) (.fork u' w') → Desc G w w'

/-- Two instances of one pattern, related by `Desc G`, fill its holes by related trees. -/
theorem desc_fill {G : Tree → Tree → Prop} {τ τ' : Nat → Tree} :
    ∀ {P : HTree Nat}, Desc G (fill τ P) (fill τ' P) → ∀ i ∈ holes P, Desc G (τ i) (τ' i)
  | .hole _, h, i, hi => by
    simp only [holes, List.mem_singleton] at hi; subst hi; exact h
  | .leaf, _, i, hi => by simp [holes] at hi
  | .stem p, h, i, hi => desc_fill (P := p) (.stem h) i hi
  | .fork p q, h, i, hi => by
    simp only [holes, List.mem_append] at hi
    rcases hi with hi | hi
    · exact desc_fill (P := p) (.left h) i hi
    · exact desc_fill (P := q) (.right h) i hi

/-- What a depth-one leaf relates (`succRel G`) is a pair of corresponding subtrees. -/
theorem succRel_desc {G : Tree → Tree → Prop} {m m' : Tree} (h : succRel G m m') : Desc G m m' := by
  rcases h with h | h
  · exact .base h
  · exact .right (u := .leaf) (u' := .leaf) (.base h)

/-- If `G` relates only naturals, so does `Desc G`. -/
theorem desc_nat {G : Tree → Tree → Prop} (hG : ∀ t t', G t t' → IsNat t ∧ IsNat t') {t t' : Tree}
    (h : Desc G t t') : IsNat t ∧ IsNat t' := by
  induction h with
  | base h => exact hG _ _ h
  | stem _ ih => exact absurd ih.1 (fun h => by cases h)
  | left _ ih =>
    obtain ⟨h1, h2⟩ := ih
    cases h1; cases h2; exact ⟨.zero, .zero⟩
  | right _ ih =>
    obtain ⟨h1, h2⟩ := ih
    cases h1; cases h2; exact ⟨‹_›, ‹_›⟩

/-! ## Holes under refinement -/

theorem mem_holes_bind_of {ρ : Nat → HTree Nat} {v x : Nat} :
    ∀ {t : HTree Nat}, v ∈ holes t → x ∈ holes (ρ v) → x ∈ holes (bind ρ t)
  | .leaf, h, _ => by simp [holes] at h
  | .stem u, h, hx => mem_holes_bind_of (t := u) h hx
  | .fork u w, h, hx => by
    simp only [holes, List.mem_append, HTree.bind] at h ⊢
    rcases h with h | h
    · exact .inl (mem_holes_bind_of h hx)
    · exact .inr (mem_holes_bind_of h hx)
  | .hole _, h, hx => by
    simp only [holes, List.mem_singleton] at h; subst h; exact hx

theorem mem_holes_subst1 {v w : Nat} {q t : HTree Nat} (h : w ∈ holes (subst1 v q t)) :
    (w ∈ holes t ∧ w ≠ v) ∨ w ∈ holes q := by
  obtain ⟨u, hu, hw⟩ := mem_holes_bind h
  by_cases e : u = v
  · subst e; simp only [↓reduceIte] at hw; exact .inr hw
  · simp only [e, ↓reduceIte, holes, List.mem_singleton] at hw
    subst hw; exact .inl ⟨hu, e⟩

theorem mem_holes_subst1_of {v w : Nat} {q t : HTree Nat} (h : w ∈ holes t) (hne : w ≠ v) :
    w ∈ holes (subst1 v q t) :=
  mem_holes_bind_of (ρ := fun u => if u = v then q else .hole u) h (by simp [hne, holes])

theorem mem_holes_subst1_q {v w : Nat} {q t : HTree Nat} (h : v ∈ holes t) (hw : w ∈ holes q) :
    w ∈ holes (subst1 v q t) :=
  mem_holes_bind_of (ρ := fun u => if u = v then q else .hole u) h (by simp [hw])

/-! ## The refinement a branch makes of a hole -/

/-- The refinement that the branch `L` makes of the hole `v`: the pattern the
filling of `v` must match for the branch to be taken. -/
def SLeaf.pat (L : SLeaf) (v : Nat) : HTree Nat := substL L.steps (.hole v)

theorem substL_cons_hole (v w : Nat) (q : HTree Nat) (s : List (Nat × HTree Nat)) :
    substL ((v, q) :: s) (.hole w) = if w = v then substL s q else substL s (.hole w) := by
  by_cases e : w = v <;> simp [substL, subst1, HTree.bind, e]

theorem substL_shift (s : List (Nat × HTree Nat)) (k : Nat) (P : HTree Nat) :
    substL s (shift k P) = bind (fun i => substL s (.hole (k + i))) P := by
  rw [substL_eq_bind, shift, bind_bind]
  rfl

theorem SLeaf.pat_pre (L : SLeaf) (v w : Nat) (q : HTree Nat) :
    (L.pre (v, q)).pat w = if w = v then substL L.steps q else L.pat w := by
  simp only [SLeaf.pat, SLeaf.pre]
  exact substL_cons_hole v w q L.steps

theorem mem_holes_shift {k w : Nat} {P : HTree Nat} (h : w ∈ holes (shift k P)) :
    ∃ i ∈ holes P, w = k + i := by
  obtain ⟨i, hi, hw⟩ := mem_holes_bind h
  simp only [holes, List.mem_singleton] at hw
  exact ⟨i, hi, hw⟩

theorem mem_holes_shift_of {k i : Nat} {P : HTree Nat} (h : i ∈ holes P) :
    k + i ∈ holes (shift k P) :=
  mem_holes_bind_of (ρ := fun i => .hole (k + i)) h (by simp [holes])

/-! ## Two fillings through one branch -/

/-- **Two fillings through one branch.** Take a leaf `L` of the splitting
walker and a filling `τ` of its holes by their types; it gives the filling
`v ↦ fill τ (L.pat v)` of the original holes. Let `σ'` be another typed filling
that agrees with it at each live hole's refinement and is related to it by
`Desc G` there. Then `σ'` is an instance of the same leaf, by a typed `τ'`, and
`τ`, `τ'` fill the holes of each refinement with corresponding subtrees. -/
theorem runS_agree (G : Tree → Tree → Prop) : ∀ (n : Nat) (Γ : List HTy) (a b : HTree Nat)
    (Ls : List SLeaf), runS n Γ a b = some Ls → Scoped Γ.length a → Scoped Γ.length b →
    ∀ L ∈ Ls, ∀ τ, HTyped L.ctx τ → ∀ σ', HTyped Γ σ' →
    (∀ v, v ∈ holes a ∨ v ∈ holes b →
      AgreeAt (L.pat v) (fill τ (L.pat v)) (σ' v) ∧ Desc G (fill τ (L.pat v)) (σ' v)) →
    ∃ τ', HTyped L.ctx τ' ∧ (∀ v < Γ.length, σ' v = fill τ' (L.pat v)) ∧
      ∀ v, v ∈ holes a ∨ v ∈ holes b → ∀ x ∈ holes (L.pat v), Desc G (τ x) (τ' x) := by
  intro n
  induction n with
  | zero => intro Γ a b Ls h; simp [runS] at h
  | succ n ih =>
    intro Γ a b Ls h ha hb L hL τ hτ σ' hσ' hag
    rcases hB : runB (n + 1) a b with ⟨r, k⟩ | v | _
    · simp only [runS, hB, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hL
      subst hL
      refine ⟨fun x => if x < Γ.length then σ' x else τ x, fun x => ?_, fun v hv => ?_,
        fun v hv x hx => ?_⟩
      · by_cases hx : x < Γ.length
        · simp only [hx, ↓reduceIte]; exact hσ' x
        · simp only [hx, ↓reduceIte]; exact hτ x
      · simp [SLeaf.pat, substL, fill, hv]
      · simp only [SLeaf.pat, substL, holes, List.mem_singleton] at hx
        subst hx
        have hlt : x < Γ.length := by
          rcases hv with hv | hv
          · exact ha _ hv
          · exact hb _ hv
        have := (hag x hv).2
        simp only [SLeaf.pat, substL, fill] at this
        simp only [hlt, ↓reduceIte]; exact this
    · rw [runS_split hB] at h
      obtain ⟨p, hp, Ls', h', L', hL', rfl⟩ := splitAll_mem h L hL
      have hv0 := runB_stuck _ _ _ _ hB
      have hv0lt : v < Γ.length := by
        rcases hv0 with hv | hv
        · exact ha _ hv
        · exact hb _ hv
      have hwf := sig_wf _ p hp
      let k := Γ.length
      let q := shift k p.shape
      let ρ : Nat → HTree Nat := fun i => L'.pat (k + i)
      have hpat : ∀ w, (L'.pre (v, q)).pat w = if w = v then bind ρ p.shape else L'.pat w := by
        intro w
        rw [SLeaf.pat_pre, substL_shift]
        rfl
      -- the pattern `σ'` takes at `v`
      obtain ⟨p', hp', τ0, hτ0, e0⟩ := sig_cover _ _ (hσ' v)
      have hagv := hag v hv0
      rw [hpat v, ite_eq_left rfl, e0] at hagv
      obtain rfl : p = p' := sig_agree_eq hp hp' hagv.1
      have hagi := agreeAt_bind hagv.1
      have hdi : ∀ i ∈ holes p.shape, Desc G (fill τ (ρ i)) (τ0 i) := by
        have := hagv.2
        rw [fill_bind] at this
        exact desc_fill this
      -- extend `σ'` by the pattern's holes
      let σ'' : Nat → Tree := fun w => if w < k then σ' w else τ0 (w - k)
      have hσ'' : HTyped (Γ ++ p.tys) σ'' := by
        intro w
        by_cases hw : w < k
        · simp only [σ'', hw, ↓reduceIte, tyAt_append_lt Γ p.tys w hw]; exact hσ' w
        · have : w = k + (w - k) := by omega
          simp only [σ'', hw, ↓reduceIte]
          rw [this, tyAt_append_add]
          simp only [k, Nat.add_sub_cancel_left]
          exact hτ0 _
      have hσ''k : ∀ i, σ'' (k + i) = τ0 i := by
        intro i
        have : ¬ (k + i < k) := by omega
        simp [σ'', this]
      have hqs : Scoped (Γ ++ p.tys).length q := by
        rw [List.length_append]; exact scoped_shift hwf k
      have hle : k ≤ (Γ ++ p.tys).length := by simp [k]
      have live : ∀ w, w ∈ holes (subst1 v q a) ∨ w ∈ holes (subst1 v q b) →
          (w ≠ v ∧ (w ∈ holes a ∨ w ∈ holes b)) ∨ ∃ i ∈ holes p.shape, w = k + i := by
        intro w hw
        rcases hw with hw | hw <;> rcases mem_holes_subst1 hw with ⟨hw, hne⟩ | hw
        · exact .inl ⟨hne, .inl hw⟩
        · exact .inr (mem_holes_shift hw)
        · exact .inl ⟨hne, .inr hw⟩
        · exact .inr (mem_holes_shift hw)
      have live' : ∀ i ∈ holes p.shape,
          k + i ∈ holes (subst1 v q a) ∨ k + i ∈ holes (subst1 v q b) := by
        intro i hi
        rcases hv0 with hv | hv
        · exact .inl (mem_holes_subst1_q hv (mem_holes_shift_of hi))
        · exact .inr (mem_holes_subst1_q hv (mem_holes_shift_of hi))
      have live'' : ∀ w, w ≠ v → (w ∈ holes a ∨ w ∈ holes b) →
          w ∈ holes (subst1 v q a) ∨ w ∈ holes (subst1 v q b) := by
        intro w hne hw
        rcases hw with hw | hw
        · exact .inl (mem_holes_subst1_of hw hne)
        · exact .inr (mem_holes_subst1_of hw hne)
      obtain ⟨τ', hτ', heq, hdesc⟩ := ih _ _ _ _ h' (scoped_subst1 (scoped_mono ha hle) hqs)
        (scoped_subst1 (scoped_mono hb hle) hqs) L' hL' τ hτ σ'' hσ'' (by
          intro w hw
          rcases live w hw with ⟨hne, hw'⟩ | ⟨i, hi, rfl⟩
          · have hlt : w < k := by
              rcases hw' with hw' | hw'
              · exact ha _ hw'
              · exact hb _ hw'
            have := hag w hw'
            rw [hpat w, ite_eq_right hne] at this
            simp only [σ'', hlt, ↓reduceIte]
            exact this
          · rw [hσ''k]
            exact ⟨hagi i hi, hdi i hi⟩)
      refine ⟨τ', hτ', fun w hw => ?_, fun w hw x hx => ?_⟩
      · rw [hpat w]
        by_cases e : w = v
        · subst e
          rw [ite_eq_left rfl, e0, fill_bind]
          apply fill_congr
          intro i hi
          have hi' : i < p.tys.length := by
            have := hi; rw [hwf, List.mem_range] at this; exact this
          rw [← hσ''k i]
          exact heq _ (by simp [k]; omega)
        · rw [ite_eq_right e]
          have := heq w (Nat.lt_of_lt_of_le hw hle)
          simp only [σ'', show w < k from hw, ↓reduceIte] at this
          exact this
      · rw [hpat w] at hx
        by_cases e : w = v
        · subst e
          rw [ite_eq_left rfl] at hx
          obtain ⟨i, hi, hx⟩ := mem_holes_bind hx
          exact hdesc _ (live' i hi) x hx
        · rw [ite_eq_right e] at hx
          exact hdesc w (live'' w e hw) x hx
    · simp [runS, hB] at h

/-- The holes of a leaf's result lie in the refinements of the live holes. -/
theorem runS_res_holes {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) {L : SLeaf} (hL : L ∈ Ls) {x : Nat} (hx : x ∈ holes L.res) :
    ∃ v, (v ∈ holes a ∨ v ∈ holes b) ∧ x ∈ holes (L.pat v) := by
  rcases (runS_sound n Γ a b Ls h L hL).holes_sub x hx with hx | hx
  · rw [substL_eq_bind] at hx
    obtain ⟨v, hv, hx⟩ := mem_holes_bind hx
    exact ⟨v, .inl hv, hx⟩
  · rw [substL_eq_bind] at hx
    obtain ⟨v, hv, hx⟩ := mem_holes_bind hx
    exact ⟨v, .inr hv, hx⟩

/-- **Parametricity across a split of any depth.** Let the splitting walker
answer a run on holes typed by `Γ` (any number, any types) with leaves `Ls`, of
any depth. Let `σ` be an instance of the leaf `L` (by `τ`), and let `σ'` be a
typed filling related to `σ` by `G` hole by hole, and agreeing with it at every
node of `L`'s refinement of each hole. Then `σ'` is an instance of the same leaf,
and of no other; disp's evaluator answers both filled runs at exactly `L`'s
count; and the two results are `L`'s result filled by `τ` and `τ'`, which put
corresponding subtrees of `G`-related trees (`Desc G`) at each of its holes. -/
theorem split_free {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) (ha : Scoped Γ.length a) (hb : Scoped Γ.length b)
    {L : SLeaf} (hL : L ∈ Ls) {σ σ' τ : Nat → Tree} (hτ : L.Inst Γ.length σ τ)
    (hσ' : HTyped Γ σ') (G : Tree → Tree → Prop) (hG : ∀ v < Γ.length, G (σ v) (σ' v))
    (hag : ∀ v < Γ.length, AgreeAt (L.pat v) (σ v) (σ' v)) :
    ∃ τ', L.Inst Γ.length σ' τ' ∧ (∀ x ∈ holes L.res, Desc G (τ x) (τ' x)) ∧
      EvalDisp (fill σ a) (fill σ b) (fill τ L.res) L.cost ∧
      EvalDisp (fill σ' a) (fill σ' b) (fill τ' L.res) L.cost ∧
      ∀ L' ∈ Ls, ∀ τ'', L'.Inst Γ.length σ' τ'' → L' = L := by
  have live : ∀ v, v ∈ holes a ∨ v ∈ holes b → v < Γ.length := by
    intro v hv
    rcases hv with hv | hv
    · exact ha _ hv
    · exact hb _ hv
  obtain ⟨τ', hτ', heq, hdesc⟩ := runS_agree G n Γ a b Ls h ha hb L hL τ hτ.1 σ' hσ' (by
    intro v hv
    have e := hτ.2 v (live v hv)
    rw [← SLeaf.pat] at e
    rw [← e]
    exact ⟨hag v (live v hv), .base (hG v (live v hv))⟩)
  have hi' : L.Inst Γ.length σ' τ' := ⟨hτ', heq⟩
  refine ⟨τ', hi', fun x hx => ?_, ?_, ?_,
    fun L' hL' τ'' h'' => runS_unique_inst h ha hb hL' hL h'' hi'⟩
  · obtain ⟨v, hv, hx⟩ := runS_res_holes h hL hx
    exact hdesc v hv x hx
  · rw [hτ.fill_eq ha, hτ.fill_eq hb]; exact runS_fill h hL τ
  · rw [hi'.fill_eq ha, hi'.fill_eq hb]; exact runS_fill h hL τ'

/-- Two instances of one leaf agree at its refinements. -/
theorem SLeaf.Inst.agree {k : Nat} {L : SLeaf} {σ σ' τ τ' : Nat → Tree} (h : L.Inst k σ τ)
    (h' : L.Inst k σ' τ') : ∀ v < k, AgreeAt (L.pat v) (σ v) (σ' v) := by
  intro v hv
  rw [h.2 v hv, h'.2 v hv]
  exact agreeAt_fill τ τ' _

/-- **Agreement is exactly what is needed.** For `σ` an instance of the leaf `L`,
a typed filling `σ'` is an instance of the same leaf exactly when it agrees with
`σ` at every node of `L`'s refinement of each hole. -/
theorem same_branch_iff {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) (ha : Scoped Γ.length a) (hb : Scoped Γ.length b)
    {L : SLeaf} (hL : L ∈ Ls) {σ σ' τ : Nat → Tree} (hτ : L.Inst Γ.length σ τ)
    (hσ' : HTyped Γ σ') :
    (∃ τ', L.Inst Γ.length σ' τ') ↔ ∀ v < Γ.length, AgreeAt (L.pat v) (σ v) (σ' v) := by
  constructor
  · rintro ⟨τ', h'⟩; exact hτ.agree h'
  · intro hag
    obtain ⟨τ', h', _⟩ :=
      split_free h ha hb hL hτ hσ' (fun _ _ => True) (fun _ _ => trivial) hag
    exact ⟨τ', h'⟩

/-! ## Relations that agree to the depth of a branch -/

/-- **`G` agrees to the depth of the branch `L`**: any two trees of a hole's type
that `G` relates have the same constructor at every node of `L`'s refinement of
that hole. -/
def AgreesWith (G : Tree → Tree → Prop) (Γ : List HTy) (L : SLeaf) : Prop :=
  ∀ v < Γ.length, ∀ t t', (tyAt Γ v).Mem t → (tyAt Γ v).Mem t' → G t t' →
    AgreeAt (L.pat v) t t'

/-- **Parametricity across a split tree of any depth.** Let the splitting walker
answer a run on holes typed by `Γ` with leaves `Ls`, and let `G` agree to the
depth of every leaf. Two typed fillings related hole by hole by `G` are
instances of one leaf, and of no other; disp's evaluator answers both at that
leaf's count, with its result filled by `τ` and `τ'`, which put corresponding
subtrees of `G`-related trees at each of its holes. -/
theorem split_free_rel {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) (ha : Scoped Γ.length a) (hb : Scoped Γ.length b)
    {G : Tree → Tree → Prop} (hG : ∀ L ∈ Ls, AgreesWith G Γ L) {σ σ' : Nat → Tree}
    (hσ : HTyped Γ σ) (hσ' : HTyped Γ σ') (hr : ∀ v < Γ.length, G (σ v) (σ' v)) :
    ∃ L ∈ Ls, ∃ τ τ', L.Inst Γ.length σ τ ∧ L.Inst Γ.length σ' τ' ∧
      (∀ x ∈ holes L.res, Desc G (τ x) (τ' x)) ∧
      EvalDisp (fill σ a) (fill σ b) (fill τ L.res) L.cost ∧
      EvalDisp (fill σ' a) (fill σ' b) (fill τ' L.res) L.cost ∧
      (∀ L' ∈ Ls, ∀ τ'', L'.Inst Γ.length σ τ'' → L' = L) ∧
      (∀ L' ∈ Ls, ∀ τ'', L'.Inst Γ.length σ' τ'' → L' = L) := by
  obtain ⟨L, hL, τ, hτ⟩ := runS_cover n Γ a b Ls h ha hb σ hσ
  obtain ⟨τ', hi', hd, e1, e2, u'⟩ := split_free h ha hb hL hτ hσ' G hr
    (fun v hv => hG L hL v hv _ _ (hσ v) (hσ' v) (hr v hv))
  exact ⟨L, hL, τ, τ', hτ, hi', hd, e1, e2,
    fun L' hL' τ'' h'' => runS_unique_inst h ha hb hL' hL h'' hτ, u'⟩

/-- The depth-one condition of `SealingSplit` is agreement to the depth of
both depth-one branches. -/
theorem respectsSplit_agreesWith {G : Tree → Tree → Prop} (hG : RespectsSplit G)
    {r0 r1 : HTree Nat} {c0 c1 : Nat} :
    AgreesWith G [.nat] ⟨[(0, .leaf)], [.nat], r0, c0⟩ ∧
    AgreesWith G [.nat] ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], r1, c1⟩ := by
  have hc : ∀ t t', IsNat t → IsNat t' → G t t' → ctor t = ctor t' := by
    intro t t' ht ht' hr
    have := hG t t' ht ht' hr
    cases ht <;> cases ht' <;> simp_all [ctor]
  have hl : ∀ t, IsNat t → kidL t = .leaf := by
    intro t ht; cases ht <;> rfl
  constructor <;> intro v hv t t' ht ht' hr <;> obtain rfl : v = 0 := by simp at hv; omega
  · exact hc t t' ht ht' hr
  · exact ⟨hc t t' ht ht' hr, by simp [hl t ht, hl t' ht', AgreeAt, ctor], trivial⟩

/-! ## Agreement to a depth, for naturals -/

/-- disp's natural `d`: `succ^d zero`. -/
def dnat : Nat → Tree
  | 0 => .leaf
  | d + 1 => .fork .leaf (dnat d)

theorem isNat_dnat : ∀ d, IsNat (dnat d)
  | 0 => .zero
  | d + 1 => .succ (isNat_dnat d)

/-- Two naturals agree to depth `d`: the same constructor at each of the first
`d` places of the spine of successors, so both are at least `d`, or they are
equal and below `d`. -/
def AgreeTo : Nat → Tree → Tree → Prop
  | 0, _, _ => True
  | d + 1, t, t' => ctor t = ctor t' ∧ AgreeTo d (kidR t) (kidR t')

/-- `d` and `d + 1` agree to depth `d` and not to depth `d + 1`. -/
theorem agreeTo_dnat :
    ∀ d, AgreeTo d (dnat d) (dnat (d + 1)) ∧ ¬ AgreeTo (d + 1) (dnat d) (dnat (d + 1))
  | 0 => ⟨trivial, by simp [AgreeTo, dnat, ctor]⟩
  | d + 1 => by
    have ih := agreeTo_dnat d
    exact ⟨⟨rfl, ih.1⟩, fun h => ih.2 h.2⟩

/-- The refinements a split on naturals makes: `zero`, `succ` of one, or a hole. -/
inductive NatShape : HTree Nat → Prop where
  | hole (x) : NatShape (.hole x)
  | zero : NatShape .leaf
  | succ {P} : NatShape P → NatShape (.fork .leaf P)

/-- How deep a natural refinement splits: one place for each constructor. -/
def natDepth : HTree Nat → Nat
  | .leaf => 1
  | .fork .leaf P => natDepth P + 1
  | _ => 0

/-- **For naturals, agreement at a refinement is agreement to its depth.** -/
theorem agreeAt_of_agreeTo {P : HTree Nat} (hP : NatShape P) :
    ∀ {t t' : Tree}, IsNat t → IsNat t' → AgreeTo (natDepth P) t t' → AgreeAt P t t' := by
  induction hP with
  | hole x => intros; trivial
  | zero => intro t t' _ _ h; exact h.1
  | succ hP ih =>
    intro t t' ht ht' h
    refine ⟨h.1, ?_, ?_⟩
    · cases ht <;> cases ht' <;> rfl
    · exact ih (by cases ht <;> first | exact .zero | assumption)
        (by cases ht' <;> first | exact .zero | assumption) h.2

/-! ## Examples: the condition cannot be weakened by one level -/

/-- `λh. h △ △`: on a natural, `pred (pred h)`, with `stem △` at `1` and `1` at `0`. -/
def peel2T : Tree := Expr.lam ρ0 (.app (.app (.var none) (.const .leaf)) (.const .leaf))

/-- `λh. h △ △ △`. -/
def peel3T : Tree :=
  Expr.lam ρ0 (.app (.app (.app (.var none) (.const .leaf)) (.const .leaf)) (.const .leaf))

/-- If `G` relates only naturals, a stem and `△` are not filled from one
skeleton with holes related by `Desc G`. -/
theorem no_skel_stem_leaf {G : Tree → Tree → Prop} (hG : ∀ t t', G t t' → IsNat t ∧ IsNat t')
    {u : Tree} : ¬ ∃ (t : HTree Nat) (τ τ' : Nat → Tree),
      (∀ x ∈ holes t, Desc G (τ x) (τ' x)) ∧ fill τ t = .stem u ∧ fill τ' t = .leaf := by
  rintro ⟨t, τ, τ', hd, e, e'⟩
  cases t with
  | leaf => cases e
  | stem _ => cases e'
  | fork _ _ => cases e'
  | hole x =>
    simp only [fill] at e e'
    have := (desc_nat hG (hd x (by simp [holes]))).1
    rw [e] at this
    cases this

/-- **Agreement to depth `1` is not enough for a split of depth `2`.** `λh. h △ △`
splits into three branches, `0`, `1` and at least `2`, all at count 3. Relate
`1` to `2`: they agree to depth 1, not 2, and `G` does not agree to the depth of
the branch `1` selects. The conclusion of `split_free_rel` fails: the answers,
`stem △` and `△`, have no common skeleton with holes related by `Desc G`, at
any count. -/
theorem split_agree_needed_two :
    let G : Tree → Tree → Prop := fun t t' => t = dnat 1 ∧ t' = dnat 2
    AgreeTo 1 (dnat 1) (dnat 2) ∧ ¬ AgreeTo 2 (dnat 1) (dnat 2) ∧
    runS 20 [.nat] (ofTree peel2T) (.hole 0) = some
      [⟨[(0, .leaf)], [.nat], .fork .leaf .leaf, 3⟩,
       ⟨[(0, .fork .leaf (.hole 1)), (1, .leaf)], [.nat, .nat], .stem .leaf, 3⟩,
       ⟨[(0, .fork .leaf (.hole 1)), (1, .fork .leaf (.hole 2))], [.nat, .nat, .nat], .hole 2, 3⟩] ∧
    ¬ AgreesWith G [.nat] ⟨[(0, .fork .leaf (.hole 1)), (1, .leaf)], [.nat, .nat], .stem .leaf, 3⟩ ∧
    ¬ ∃ (t : HTree Nat) (τ τ' : Nat → Tree) (k : Nat), (∀ x ∈ holes t, Desc G (τ x) (τ' x)) ∧
      EvalDisp peel2T (dnat 1) (fill τ t) k ∧ EvalDisp peel2T (dnat 2) (fill τ' t) k := by
  intro G
  refine ⟨(agreeTo_dnat 1).1, (agreeTo_dnat 1).2, by decide, fun hA => ?_, ?_⟩
  · have := hA 0 (by decide) (dnat 1) (dnat 2) (isNat_dnat 1) (isNat_dnat 2) ⟨rfl, rfl⟩
    simp [SLeaf.pat, substL, subst1, HTree.bind, AgreeAt, dnat, ctor, kidR, kidL] at this
  · rintro ⟨t, τ, τ', k, hd, h1, h2⟩
    have e1 := h1.det (runDisp_sound 50 _ _ _ _
      (by decide : runDisp 50 peel2T (dnat 1) = some (.stem .leaf, 3)))
    have e2 := h2.det (runDisp_sound 50 _ _ _ _
      (by decide : runDisp 50 peel2T (dnat 2) = some (.leaf, 3)))
    exact no_skel_stem_leaf (G := G) (fun t t' h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨isNat_dnat 1, isNat_dnat 2⟩) ⟨t, τ, τ', hd, e1.1, e2.1⟩

/-- **Agreement to depth `2` is not enough for a split of depth `3`.** The same
for `λh. h △ △ △`, with `2` related to `3`. -/
theorem split_agree_needed_three :
    let G : Tree → Tree → Prop := fun t t' => t = dnat 2 ∧ t' = dnat 3
    AgreeTo 2 (dnat 2) (dnat 3) ∧ ¬ AgreeTo 3 (dnat 2) (dnat 3) ∧
    runS 20 [.nat] (ofTree peel3T) (.hole 0) = some
      [⟨[(0, .leaf)], [.nat], .leaf, 4⟩,
       ⟨[(0, .fork .leaf (.hole 1)), (1, .leaf)], [.nat, .nat], .fork .leaf .leaf, 4⟩,
       ⟨[(0, .fork .leaf (.hole 1)), (1, .fork .leaf (.hole 2)), (2, .leaf)],
         [.nat, .nat, .nat], .stem .leaf, 4⟩,
       ⟨[(0, .fork .leaf (.hole 1)), (1, .fork .leaf (.hole 2)), (2, .fork .leaf (.hole 3))],
         [.nat, .nat, .nat, .nat], .hole 3, 4⟩] ∧
    ¬ AgreesWith G [.nat] ⟨[(0, .fork .leaf (.hole 1)), (1, .fork .leaf (.hole 2)), (2, .leaf)],
         [.nat, .nat, .nat], .stem .leaf, 4⟩ ∧
    ¬ ∃ (t : HTree Nat) (τ τ' : Nat → Tree) (k : Nat), (∀ x ∈ holes t, Desc G (τ x) (τ' x)) ∧
      EvalDisp peel3T (dnat 2) (fill τ t) k ∧ EvalDisp peel3T (dnat 3) (fill τ' t) k := by
  intro G
  refine ⟨(agreeTo_dnat 2).1, (agreeTo_dnat 2).2, by decide, fun hA => ?_, ?_⟩
  · have := hA 0 (by decide) (dnat 2) (dnat 3) (isNat_dnat 2) (isNat_dnat 3) ⟨rfl, rfl⟩
    simp [SLeaf.pat, substL, subst1, HTree.bind, AgreeAt, dnat, ctor, kidR, kidL] at this
  · rintro ⟨t, τ, τ', k, hd, h1, h2⟩
    have e1 := h1.det (runDisp_sound 50 _ _ _ _
      (by decide : runDisp 50 peel3T (dnat 2) = some (.stem .leaf, 4)))
    have e2 := h2.det (runDisp_sound 50 _ _ _ _
      (by decide : runDisp 50 peel3T (dnat 3) = some (.leaf, 4)))
    exact no_skel_stem_leaf (G := G) (fun t t' h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨isNat_dnat 2, isNat_dnat 3⟩) ⟨t, τ, τ', hd, e1.1, e2.1⟩

end Tree
end TreeCalculus

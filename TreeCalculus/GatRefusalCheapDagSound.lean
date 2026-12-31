/-
# Own-box soundness for the fixed-shape shared checker

Old templates can be filled by new proofs because new mp/nec preserve
exactly the old physical overhead. A seal's inner old template remains
old syntax. The two cache instructions and specialized shared seal are
then sound for the new checker's own bounded provability.

**`grc14DagSound`** proves soundness under the new interpretation and its
explicit axiom-truth hypothesis; **`grc14DagConsistent0`** discharges this
for the concrete Ax0 theory. **`grc14DagSharedBox`** prices the specialized
shared transformer, while **`grc14DagPrv_tree_iff`** and
**`grc14DagSearch_iff`** identify actual bounded serialized acceptance.

Not proved here. Soundness for an arbitrary axiom program is conditional
on `grc14DagAxTrue`; old truth does not imply it. New boxes are not frozen
old boxes, and no same-budget transfer to original proof search is proved.
-/
import TreeCalculus.GatRefusalCheapDag

namespace TreeCalculus
namespace Gat

def grc14DagPrv (Ax : Tree) (n : Nat) (s : Tree) : Prop :=
  ∃ p, grc14DagR Ax p s ∧ grc14DagSize p ≤ n

theorem grc14DagMono {Ax s : Tree} {a b : Nat} (hab : a ≤ b)
    (h : grc14DagPrv Ax a s) : grc14DagPrv Ax b s := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, hp, by omega⟩

theorem grc14DagInclude {Ax s : Tree} {n : Nat} (h : gpwPrv Ax n s) :
    grc14DagPrv Ax n s := by
  obtain ⟨p, c, hp, hc⟩ := h
  exact ⟨.old p, .old hp, by rw [grc14DagSize_old, ← gpwR_size hp rfl]; exact hc⟩

theorem grc14DagMP {Ax A B : Tree} {a b : Nat}
    (h1 : grc14DagPrv Ax a (gpwImp A B)) (h2 : grc14DagPrv Ax b A) :
    grc14DagPrv Ax (a + b + 5) B := by
  obtain ⟨p, hp, hs1⟩ := h1
  obtain ⟨q, hq, hs2⟩ := h2
  exact ⟨.mp p q, .mp hp hq, by rw [grc14DagSize_mp]; omega⟩

theorem grc14DagNec {Ax s : Tree} {a k : Nat}
    (h : grc14DagPrv Ax a s) (hak : a ≤ k) :
    grc14DagPrv Ax (a + (gpwN k).size + 7) (gpwBx k s) := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨.nec (gpwN k) p, .nec hp (by rw [gpwVal_N]; omega),
    by rw [grc14DagSize_nec]; omega⟩

def grc14DagCtxOK (Ax ctx : Tree) : Prop :=
  ∀ i e, gpwNth ctx i = some e → grc14DagPrv Ax (gpwVal (gpwEntK e)) (gpwEntS e)

/-- Actual old template filling, with new witnesses and the old nominal bound. -/
theorem grc14DagFillOld {Ax : Tree} : ∀ {ctx t s : Tree} {c : Nat},
    GpwChkR Ax ctx t s c → grc14DagCtxOK Ax ctx → grc14DagPrv Ax c s := by
  intro ctx t s c h
  induction h with
  | k _ A B => intro _; exact grc14DagInclude (gpwPrv_K Ax A B)
  | s _ A B C => intro _; exact grc14DagInclude (gpwPrv_S Ax A B C)
  | mp _ _ ih1 ih2 => intro hc; exact grc14DagMP (ih1 hc) (ih2 hc)
  | run hv =>
    intro _
    have h : GpwChkR Ax .leaf _ _ _ := .run hv
    exact grc14DagInclude ⟨_, _, h, Nat.le_refl _⟩
  | nec hp hk ih =>
    intro hc
    obtain ⟨p, hp, hs⟩ := ih hc
    exact ⟨.nec _ p, .nec hp (by omega), by rw [grc14DagSize_nec]; omega⟩
  | @bc ctx kN n f x m g y r h1 h2 =>
    intro _
    have h : GpwChkR Ax .leaf _ _ _ := .bc (kN := kN) h1 h2
    exact grc14DagInclude ⟨_, _, h, Nat.le_refl _⟩
  | tmpl ht hk _ =>
    intro _
    have h : GpwChkR Ax .leaf _ _ _ := .tmpl ht hk
    exact grc14DagInclude ⟨_, _, h, Nat.le_refl _⟩
  | hyp hx => intro hc; exact hc _ _ hx
  | ax hx =>
    intro _
    have h : GpwChkR Ax .leaf _ _ _ := .ax hx
    exact grc14DagInclude ⟨_, _, h, Nat.le_refl _⟩

/-- Same sentence constructors; boxes now name this new checker's proofs. -/
def grc14DagTrue (Ax : Tree) : Tree → Prop
  | .fork .leaf (.fork A B) => grc14DagTrue Ax A → grc14DagTrue Ax B
  | .fork (.stem .leaf) (.fork f (.fork x v)) => ∃ n, Tree.ap n f x = some v
  | .fork (.stem (.stem .leaf)) (.fork kN (.fork f x)) =>
    ∃ n s, Tree.ap n f x = some s ∧ grc14DagPrv Ax (gpwVal kN) s
  | _ => False

theorem grc14DagQ_true {Ax kN s : Tree} :
    grc14DagTrue Ax (gpwQ kN s) ↔ grc14DagPrv Ax (gpwVal kN) s := by
  constructor
  · rintro ⟨n, c, h1, h2⟩
    have e := gpvAp_K h1
    subst e
    exact h2
  · intro h
    exact ⟨1, s, gpvAp_K1 _ _, h⟩

def grc14DagAxTrue (Ax : Tree) : Prop :=
  ∀ n Y s, Tree.ap n Ax Y = some s → grc14DagTrue Ax s

theorem grc14DagChain_true {Ax : Tree} : ∀ (hs X : Tree),
    (grc14DagCtxOK Ax hs → grc14DagTrue Ax X) → grc14DagTrue Ax (gpwChain hs X)
  | .leaf, X, h => h (fun i e he => by simp [gpwNth] at he)
  | .stem _, X, h => h (fun i e he => by simp [gpwNth] at he)
  | .fork e r, X, h => by
    show grc14DagTrue Ax (gpwQ (gpwEntK e) (gpwEntS e)) →
      grc14DagTrue Ax (gpwChain r X)
    intro he
    apply grc14DagChain_true r X
    intro hr
    apply h
    intro i e' hi
    cases i with
    | zero =>
      simp only [gpwNth, Option.some.injEq] at hi
      subst hi
      exact grc14DagQ_true.1 he
    | succ i => exact hr i e' hi

/-- Old accepted syntax is sound under new boxes, by new-witness filling. -/
theorem grc14DagOldSound {Ax : Tree} (hAx : grc14DagAxTrue Ax) :
    ∀ {ctx t s : Tree} {c : Nat}, GpwChkR Ax ctx t s c →
      ctx = .leaf → grc14DagTrue Ax s := by
  intro ctx t s c h
  induction h with
  | k => intro _; exact fun a _ => a
  | s => intro _; exact fun h1 h2 h3 => h1 h3 (h2 h3)
  | mp _ _ ih1 ih2 => intro e; exact (ih1 e) (ih2 e)
  | run hv => intro _; exact ⟨_, hv⟩
  | nec hp hk _ =>
    intro e
    subst e
    exact grc14DagQ_true.2 (grc14DagInclude ⟨_, _, hp, hk⟩)
  | bc h1 h2 =>
    intro _
    rintro ⟨n, c, h3, h4⟩
    have e := gpvAp_det h3 h1
    subst e
    exact ⟨_, _, h2, h4⟩
  | tmpl ht hk _ =>
    intro _
    exact grc14DagChain_true _ _ (fun hc =>
      grc14DagQ_true.2 (grc14DagMono hk (grc14DagFillOld ht hc)))
  | hyp hx => intro e; subst e; simp [gpwNth] at hx
  | ax hx => intro _; exact hAx _ _ _ hx

/-- Soundness of every opcode, including the specialized shared seal.
The seal case constructs an actual cached certificate from its boxed input. -/
theorem grc14DagSound {Ax : Tree} (hAx : grc14DagAxTrue Ax)
    {p : grc14Dag} {s : Tree} (h : grc14DagR Ax p s) : grc14DagTrue Ax s := by
  induction h with
  | old hp => exact grc14DagOldSound hAx hp rfl
  | mp hp hq ihp ihq => exact ihp ihq
  | nec hp hk ih => exact grc14DagQ_true.2 ⟨_, hp, hk⟩
  | reuse hp hq hk ihp ihq => exact ihq ihp (grc14DagQ_true.2 ⟨_, hp, hk⟩)
  | @«seal» q kN lam psi hq ih =>
    intro hb
    obtain ⟨p, hp, hs⟩ := grc14DagQ_true.1 hb
    apply grc14DagQ_true.2
    refine ⟨.reuse kN p q, .reuse hp hq hs, ?_⟩
    rw [grc14DagSize_reuse, gpwVal_N]
    unfold grc14DagDelta
    omega
  | @tail p q kN lam psi hp hq hk ihp ihq =>
    apply ihp
    apply grc14DagQ_true.2
    exact ⟨.mp q p, .mp hq hp, by rw [grc14DagSize_mp]; omega⟩

theorem grc14DagAx0_true : grc14DagAxTrue gpwAx0 := by
  intro n Y s h
  have e := gpvAp_K h
  subst e
  exact fun h => h

theorem grc14DagConsistent0 (n : Nat) : ¬ grc14DagPrv gpwAx0 n .leaf := by
  rintro ⟨p, hp, _⟩
  exact grc14DagSound grc14DagAx0_true hp

/-- Generic unrelated witnesses remain additive; this is not a max rule. -/
theorem grc14DagMP_additive (p q : grc14Dag) :
    grc14DagSize (.mp p q) = grc14DagSize p + grc14DagSize q + 5 :=
  grc14DagSize_mp p q

/-- Actual specialized shared box transformer, including its serialized size. -/
theorem grc14DagSharedBox {Ax lam psi kN : Tree} {q : grc14Dag}
    (hq : grc14DagR Ax q (gpwImp lam (gpwImp (gpwQ kN lam) psi))) :
    grc14DagR Ax (.seal kN q)
        (gpwImp (gpwQ kN lam) (gpwBx (gpwVal kN + grc14DagDelta kN q) psi)) ∧
    grc14DagSize (.seal kN q) = grc14DagDelta kN q + 1 := by
  exact ⟨.seal hq, by rw [grc14DagSize_seal]; unfold grc14DagDelta; omega⟩

/-- The actual serialized checker is sound for its own interpretation. -/
theorem grc14DagTreeCheck_true {Ax t s : Tree} (hAx : grc14DagAxTrue Ax)
    (h : grc14DagTreeCheck Ax t = some s) : grc14DagTrue Ax s := by
  obtain ⟨p, _, hp⟩ := grc14DagTreeCheck_sound h
  exact grc14DagSound hAx hp

/-- Physical bounded provability is exactly bounded serialized acceptance. -/
theorem grc14DagPrv_tree_iff {Ax s : Tree} {k : Nat} :
    grc14DagPrv Ax k s ↔ ∃ t, grc14DagTreeCheck Ax t = some s ∧ t.size ≤ k := by
  constructor
  · rintro ⟨p, hp, hs⟩
    exact ⟨grc14DagCode p, grc14DagTreeCheck_complete hp, hs⟩
  · rintro ⟨t, ht, hs⟩
    obtain ⟨p, he, hp⟩ := grc14DagTreeCheck_sound ht
    exact ⟨p, hp, by unfold grc14DagSize; rw [he]; exact hs⟩

/-- Search is finite and checks the serialized trees themselves. -/
def grc14DagSearch (Ax : Tree) (k : Nat) (s : Tree) : Bool :=
  (gpwAll k).any (fun t => decide (t.size ≤ k) && decide (grc14DagTreeCheck Ax t = some s))

theorem grc14DagSearch_iff {Ax s : Tree} {k : Nat} :
    grc14DagSearch Ax k s = true ↔ grc14DagPrv Ax k s := by
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact grc14DagPrv_tree_iff.2 ⟨t, ht.2, ht.1⟩
  · intro h
    obtain ⟨t, ht, hs⟩ := grc14DagPrv_tree_iff.1 h
    apply List.any_eq_true.2
    exact ⟨t, gpwAll_complete k t hs, by simp [ht, hs]⟩

end Gat
end TreeCalculus

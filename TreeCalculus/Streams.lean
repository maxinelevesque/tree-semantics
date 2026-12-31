/-
# Guarded recursive streams: where `▷` cannot be dropped

For function types the later modality turned out to be redundant: every call
costs a step, and the step pays for the induction (`Tree.slob_now_le`). For
recursive data it is not. On an eager evaluator an infinite stream has to be
a function, a thunk that answers `△` with a pair `△ h t` of a head and the
rest of the stream. A recursive definition of a stream is productive when it
produces an element before it uses itself: that is the `▷`, counted in
elements rather than steps. This module proves that the guarded rule gives
productivity on disp's evaluator, and that without the guard it fails.

* `StrT`, `Productive`              "produces at least `n` elements of `A`", and every `n`
* `StrT_gfix`                       `StrT` is the unique fixed point of a contractive
                                    transformer (`Tree.gfix`): stage `0` is unrestricted,
                                    stage `n + 1` is a thunk answering a head in `A` and a
                                    tail good for `n` elements (the guarded recursive type
                                    `Str A ≅ A × ▷ Str A`, with this boundary convention)
* `Productive.unfold`               a productive stream answers with a head in `A` and a
                                    productive tail
* `stream_lob`                      **the guarded rule**: a generator that turns a stream good
                                    for `n` elements into one good for `n + 1` has a productive
                                    fixed point
* `unguarded_fails`                 **the guard is needed**: the identity preserves "good for
                                    `n` elements" and its fixed point produces nothing
* `ones_productive`, `ones_unfolds`  an example: the stream of ones
-/
import TreeCalculus.Guard

namespace TreeCalculus
namespace Tree
open Expr HTree

/-- `s` produces at least `n` elements, all satisfying `A`. -/
def StrT (A : Tree → Prop) : Nat → Tree → Prop
  | 0, _ => True
  | n + 1, s => ∃ h t m, EvalDisp s leaf (fork h t) m ∧ A h ∧ StrT A n t

/-- Productive: every finite prefix is produced. -/
def Productive (A : Tree → Prop) (s : Tree) : Prop := ∀ n, StrT A n s

theorem StrT.mono {A : Tree → Prop} : ∀ {n s}, StrT A (n + 1) s → StrT A n s
  | 0, _, _ => trivial
  | _ + 1, _, ⟨h, t, m, e, ha, ht⟩ => ⟨h, t, m, e, ha, StrT.mono ht⟩

/-- The transformer whose fixed point is the stream type. -/
def StrF (A : Tree → Prop) (X : Nat → Tree → Prop) : Nat → Tree → Prop
  | 0, _ => True
  | n + 1, s => ∃ h t m, EvalDisp s leaf (fork h t) m ∧ A h ∧ X n t

theorem StrF_contractive (A : Tree → Prop) : Contractive (StrF A) := by
  intro X Y n hXY s
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    simp only [StrF]
    constructor
    · rintro ⟨h, t, m, e, ha, hx⟩; exact ⟨h, t, m, e, ha, (hXY n (by omega) t).mp hx⟩
    · rintro ⟨h, t, m, e, ha, hy⟩; exact ⟨h, t, m, e, ha, (hXY n (by omega) t).mpr hy⟩

/-- **The guarded recursive type.** `StrT` is the unique fixed point of the
contractive transformer `StrF`. -/
theorem StrT_gfix (A : Tree → Prop) : ∀ n s, StrT A n s ↔ gfix (StrF A) n s :=
  gfix_unique (StrF_contractive A) (fun n s => by cases n <;> exact Iff.rfl)
    (gfix_eq (StrF_contractive A))

/-- **A productive stream answers with a head in `A` and a productive tail.** -/
theorem Productive.unfold {A : Tree → Prop} {s : Tree} (h : Productive A s) :
    ∃ hd t m, EvalDisp s leaf (fork hd t) m ∧ A hd ∧ Productive A t := by
  obtain ⟨hd, t, m, e, ha, _⟩ := h 1
  refine ⟨hd, t, m, e, ha, fun n => ?_⟩
  obtain ⟨hd', t', m', e', _, ht'⟩ := h (n + 1)
  obtain ⟨e1, _⟩ := e.det e'
  cases e1
  exact ht'

/-- **The guarded rule.** If the generator `f` turns any stream good for `n`
elements into one good for `n + 1`, its fixed point is productive. -/
theorem stream_lob {A : Tree → Prop} {f : Tree}
    (hf : ∀ n X, StrT A n X → ∃ fx, EvalD f X fx ∧ StrT A (n + 1) fx) :
    Productive A (fixOf f) := by
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨fx, hfx, hd, t, m, e, ha, ht⟩ := hf n _ ih
    obtain ⟨m1, d1⟩ := hfx.disp
    obtain ⟨k, ek, _⟩ := fixT_fold_disp d1 e
    exact ⟨hd, t, k, ek, ha, ht⟩

theorem idS_evalD (X : Tree) : EvalD idS X X := (idS_disp X).evalD

/-- The fixed point of the identity never answers. -/
theorem fixOf_idS_diverges : ∀ (m : Nat) (v r : Tree), ¬ EvalDisp (fixOf idS) v r m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro v r h
    obtain ⟨fx, m', hfx, h', hm'⟩ := fixT_unfold_disp h
    cases hfx.det (idS_evalD _)
    exact ih m' hm' v r h'

/-- **The guard is needed.** The identity turns a stream good for `n` elements
into one good for `n` elements, which is all an unguarded rule would ask, and
its fixed point produces nothing. -/
theorem unguarded_fails (A : Tree → Prop) :
    (∀ n X, StrT A n X → ∃ fx, EvalD idS X fx ∧ StrT A n fx) ∧ ¬ StrT A 1 (fixOf idS) := by
  refine ⟨fun n X h => ⟨X, idS_evalD X, h⟩, ?_⟩
  rintro ⟨hd, t, m, e, _, _⟩
  exact fixOf_idS_diverges m _ _ e

/-! ## An example: the stream of ones -/

/-- `X ↦ △ △ (△ 1 X)`: the constant function answering the pair of `1` and `X`. -/
def onesBody : Expr (Option Empty) :=
  .app (.app (.const leaf) (.const leaf)) (.app (.app (.const leaf) (.const (num 1))) (.var none))

def onesStep : Tree := lam ρ0 onesBody

def onesSkel : HTree Unit := .fork .leaf (.fork (ofTree (num 1)) (.hole ()))

theorem onesStep_eval (X : Tree) : EvalDisp onesStep X (fork leaf (fork (num 1) X)) 5 := by
  have h : runH 100 (ofTree onesStep : HTree Unit) (.hole ()) = some (onesSkel, 5) := by decide
  have := runH_fill h (fun _ => X)
  simpa [fill_ofTree, onesSkel, HTree.fill] using this

/-- **The stream of ones is productive.** -/
theorem ones_productive : Productive (fun h => h = num 1) (fixOf onesStep) := by
  refine stream_lob (fun n X hX => ⟨_, (onesStep_eval X).evalD, num 1, X, 1, .k _ _, rfl, hX⟩)

/-- Its first answer, computed: the head `1` and, as the tail, the stream
itself. -/
theorem ones_unfolds :
    (runDisp 200 (fixOf onesStep) leaf).map Prod.fst = some (fork (num 1) (fixOf onesStep)) := by
  decide

end Tree
end TreeCalculus

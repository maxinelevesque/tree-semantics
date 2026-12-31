/-
# Independent partial semantics of raw oracle program indices

**`pco14Eval_det`** proves single-valued actual oracle-relative evaluation.
The constructor equations define ordinary partial recursion plus one total
Boolean-oracle instruction. **`pco14Embed_eval`** proves exact inclusion of
the existing ordinary partial-recursive code semantics. The oracle clause
does not replace ordinary K1 application with a renamed application relation.

Not proved here. Relative recursiveness of the joint universal evaluator,
the PCA K/S laws, canonical numeral translation, and separation require
the subsequent bounded-evaluator and realization constructions.
-/
import TreeCalculusMathlib.PcaOracleCode

namespace TreeCalculus
namespace Bridge

/-- Independent partial semantics; recursive calls always decode smaller subprograms. -/
noncomputable def pco14Eval (O : Nat → Bool) (e : Nat) : Nat →. Nat :=
  match h : pco14Head e with
  | .zero => fun _ => Part.some 0
  | .succ => fun n => Part.some (n + 1)
  | .left => fun n => Part.some n.unpair.1
  | .right => fun n => Part.some n.unpair.2
  | .oracle => fun n => Part.some (if O n then 1 else 0)
  | .pair f g => fun n => Nat.pair <$> pco14Eval O f n <*> pco14Eval O g n
  | .comp f g => fun n => pco14Eval O g n >>= pco14Eval O f
  | .prec f g => Nat.unpaired fun a n =>
      n.rec (pco14Eval O f a) fun k ih =>
        ih >>= fun i => pco14Eval O g (Nat.pair a (Nat.pair k i))
  | .rfind f => Nat.unpaired fun a m =>
      (Nat.rfind fun k => (fun v => v = 0) <$> pco14Eval O f (Nat.pair a (k + m))).map
        (fun k => k + m)
termination_by e
decreasing_by
  all_goals
    have hs := pco14Head_smaller e
    simp only [h] at hs
    omega

def pco14App (O : Nat → Bool) (e n r : Nat) : Prop := r ∈ pco14Eval O e n

theorem pco14Eval_det (O : Nat → Bool) {e n r s : Nat}
    (hr : pco14App O e n r) (hs : pco14App O e n s) : r = s :=
  Part.mem_unique hr hs

@[simp] theorem pco14Eval_zero (O : Nat → Bool) (n : Nat) :
    pco14Eval O pco14Zero n = Part.some 0 := by
  rw [pco14Eval, pco14Head_zero]

@[simp] theorem pco14Eval_succ (O : Nat → Bool) (n : Nat) :
    pco14Eval O pco14Succ n = Part.some (n + 1) := by
  rw [pco14Eval, pco14Head_succ]

@[simp] theorem pco14Eval_left (O : Nat → Bool) (n : Nat) :
    pco14Eval O pco14Left n = Part.some n.unpair.1 := by
  rw [pco14Eval, pco14Head_left]

@[simp] theorem pco14Eval_right (O : Nat → Bool) (n : Nat) :
    pco14Eval O pco14Right n = Part.some n.unpair.2 := by
  rw [pco14Eval, pco14Head_right]

/-- The real oracle instruction returns its characteristic bit on every raw input. -/
@[simp] theorem pco14Eval_oracle (O : Nat → Bool) (n : Nat) :
    pco14Eval O pco14Oracle n = Part.some (if O n then 1 else 0) := by
  rw [pco14Eval, pco14Head_oracle]

theorem pco14Eval_pair (O : Nat → Bool) (f g n : Nat) :
    pco14Eval O (pco14Pair f g) n =
      Nat.pair <$> pco14Eval O f n <*> pco14Eval O g n := by
  rw [pco14Eval, pco14Head_pair]

theorem pco14Eval_comp (O : Nat → Bool) (f g n : Nat) :
    pco14Eval O (pco14Comp f g) n = pco14Eval O g n >>= pco14Eval O f := by
  rw [pco14Eval, pco14Head_comp]

theorem pco14Eval_prec (O : Nat → Bool) (f g n : Nat) :
    pco14Eval O (pco14Prec f g) n =
      n.unpaired fun a m => m.rec (pco14Eval O f a) fun k ih =>
        ih >>= fun i => pco14Eval O g (Nat.pair a (Nat.pair k i)) := by
  rw [pco14Eval, pco14Head_prec]

theorem pco14Eval_prec_zero (O : Nat → Bool) (f g a : Nat) :
    pco14Eval O (pco14Prec f g) (Nat.pair a 0) = pco14Eval O f a := by
  rw [pco14Eval_prec, Nat.unpaired, Nat.unpair_pair]
  rfl

theorem pco14Eval_prec_succ (O : Nat → Bool) (f g a k : Nat) :
    pco14Eval O (pco14Prec f g) (Nat.pair a (k + 1)) =
      pco14Eval O (pco14Prec f g) (Nat.pair a k) >>=
        fun i => pco14Eval O g (Nat.pair a (Nat.pair k i)) := by
  rw [pco14Eval_prec, pco14Eval_prec, Nat.unpaired, Nat.unpaired, Nat.unpair_pair,
    Nat.unpair_pair]

theorem pco14Eval_rfind (O : Nat → Bool) (f n : Nat) :
    pco14Eval O (pco14Rfind f) n =
      (Nat.rfind fun k => (fun v => v = 0) <$>
        pco14Eval O f (Nat.pair n.unpair.1 (k + n.unpair.2))).map
          (fun k => k + n.unpair.2) := by
  rw [pco14Eval, pco14Head_rfind]

/-- Ordinary programs are included by their actual constructor syntax. -/
def pco14Embed : Nat.Partrec.Code → Nat
  | .zero => pco14Zero
  | .succ => pco14Succ
  | .left => pco14Left
  | .right => pco14Right
  | .pair f g => pco14Pair (pco14Embed f) (pco14Embed g)
  | .comp f g => pco14Comp (pco14Embed f) (pco14Embed g)
  | .prec f g => pco14Prec (pco14Embed f) (pco14Embed g)
  | .rfind' f => pco14Rfind (pco14Embed f)

/-- **Exact ordinary partial-recursive inclusion, including undefinedness.** -/
theorem pco14Embed_eval (O : Nat → Bool) (c : Nat.Partrec.Code) (n : Nat) :
    pco14Eval O (pco14Embed c) n = Nat.Partrec.Code.eval c n := by
  induction c generalizing n with
  | zero =>
    simp only [pco14Embed, pco14Eval_zero, Nat.Partrec.Code.eval]
    rfl
  | succ => simp [pco14Embed, Nat.Partrec.Code.eval]
  | left => simp [pco14Embed, Nat.Partrec.Code.eval]
  | right => simp [pco14Embed, Nat.Partrec.Code.eval]
  | pair f g hf hg => simp only [pco14Embed, pco14Eval_pair, Nat.Partrec.Code.eval, hf, hg]
  | comp f g hf hg =>
    simp only [pco14Embed, pco14Eval_comp, Nat.Partrec.Code.eval, hg]
    rw [funext hf]
  | prec f g hf hg => simp only [pco14Embed, pco14Eval_prec, Nat.Partrec.Code.eval, hf, hg]
  | rfind' f hf => simp only [pco14Embed, pco14Eval_rfind, Nat.Partrec.Code.eval, hf, Nat.unpaired]

/-- No oracle answers are needed to realize an ordinary partial recursive function. -/
theorem pco14Ordinary_representable (O : Nat → Bool) {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ e, ∀ n, pco14Eval O e n = f n := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact ⟨pco14Embed c, fun n => (pco14Embed_eval O c n).trans (congrFun hc n)⟩

end Bridge
end TreeCalculus

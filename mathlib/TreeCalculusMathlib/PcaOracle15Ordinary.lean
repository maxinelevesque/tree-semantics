/-
# Compiling oracle instructions into ordinary partial-recursive code

`pco15ToOrdinary` replaces every oracle instruction by a supplied ordinary
Mathlib program. Its embedding is exactly `pco15Subst`, so its operational
correctness includes both directions and divergence. The transformation
is primitive recursive on actual raw indices and ordinary code.

`pco15Computable_compile` constructs this compiler for every computable
Boolean oracle. No compiler-correctness field is assumed.

Not proved here. Primitive recursiveness supplies no evaluation-time or
code-size bound. Ordinary compilation requires a program for the specified
oracle; no such program is supplied for the halting oracle.
-/
import TreeCalculusMathlib.PcaOracle15Reduction

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- Compile the existing oracle grammar to actual ordinary Mathlib code. -/
def pco15ToOrdinary (q : Nat.Partrec.Code) (e : Nat) : Nat.Partrec.Code :=
  match h : pco14Head e with
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => q
  | .pair f g => .pair (pco15ToOrdinary q f) (pco15ToOrdinary q g)
  | .comp f g => .comp (pco15ToOrdinary q f) (pco15ToOrdinary q g)
  | .prec f g => .prec (pco15ToOrdinary q f) (pco15ToOrdinary q g)
  | .rfind f => .rfind' (pco15ToOrdinary q f)
termination_by e
decreasing_by
  all_goals
    have hs := pco14Head_smaller e
    simp only [h] at hs
    omega

/-- This is the same instruction substitution, with its output in ordinary syntax. -/
theorem pco15ToOrdinary_embed (q : Nat.Partrec.Code) (e : Nat) :
    pco14Embed (pco15ToOrdinary q e) = pco15Subst (pco14Embed q) e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    have hs := pco14Head_smaller e
    rw [pco15ToOrdinary, pco15Subst]
    cases hi : pco14Head e <;> simp only [hi] at hs ⊢
    case zero => rfl
    case succ => rfl
    case left => rfl
    case right => rfl
    case pair f g => simp only [pco14Embed, ih f hs.1, ih g hs.2]
    case comp f g => simp only [pco14Embed, ih f hs.1, ih g hs.2]
    case prec f g => simp only [pco14Embed, ih f hs.1, ih g hs.2]
    case rfind f => simp only [pco14Embed, ih f hs]

theorem pco15ToOrdinary_eval (A : Nat → Bool) (q : Nat.Partrec.Code)
    (hq : ∀ n, Nat.Partrec.Code.eval q n = pco14OracleFn A n) (e n : Nat) :
    Nat.Partrec.Code.eval (pco15ToOrdinary q e) n = pco14Eval A e n := by
  have hq' : ∀ n, pco14Eval (fun _ => false) (pco14Embed q) n = pco14OracleFn A n :=
    fun n => (pco14Embed_eval _ q n).trans (hq n)
  rw [← pco14Embed_eval (fun _ => false), pco15ToOrdinary_embed]
  exact pco15Subst_eval A _ (pco14Embed q) hq' e n

/-- A finite course-of-values step in ordinary code, independent of all oracle answers. -/
def pco15OrdinaryStep (q : Nat.Partrec.Code) (previous : List Nat.Partrec.Code) :
    Nat.Partrec.Code :=
  let e := previous.length
  let m := (e - 5) / 4
  let f := (previous[m.unpair.1]?).getD .zero
  let g := (previous[m.unpair.2]?).getD .zero
  if e = 0 then .zero else
  if e = 1 then .succ else
  if e = 2 then .left else
  if e = 3 then .right else
  if e = 4 then q else
  if (e - 5) % 4 = 0 then .pair f g else
  if (e - 5) % 4 = 1 then .comp f g else
  if (e - 5) % 4 = 2 then .prec f g else
    .rfind' ((previous[m]?).getD .zero)

set_option maxHeartbeats 800000 in
theorem pco15OrdinaryStep_primrec : Primrec₂ pco15OrdinaryStep := by
  have he : Primrec (fun p : Nat.Partrec.Code × List Nat.Partrec.Code => p.2.length) :=
    Primrec.list_length.comp .snd
  have hm := Primrec.nat_div.comp
    (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4)
  have hf := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp .snd (Primrec.fst.comp (Primrec.unpair.comp hm)))
    (Primrec.const Nat.Partrec.Code.zero)
  have hg := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp .snd (Primrec.snd.comp (Primrec.unpair.comp hm)))
    (Primrec.const Nat.Partrec.Code.zero)
  have ht := Primrec.nat_mod.comp
    (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4)
  have hlast := Nat.Partrec.Code.primrec_rfind'.comp (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp .snd hm) (Primrec.const Nat.Partrec.Code.zero))
  exact Primrec.ite (Primrec.eq.comp he (Primrec.const 0)) (Primrec.const Nat.Partrec.Code.zero)
    (Primrec.ite (Primrec.eq.comp he (Primrec.const 1)) (Primrec.const Nat.Partrec.Code.succ)
      (Primrec.ite (Primrec.eq.comp he (Primrec.const 2)) (Primrec.const Nat.Partrec.Code.left)
        (Primrec.ite (Primrec.eq.comp he (Primrec.const 3)) (Primrec.const Nat.Partrec.Code.right)
          (Primrec.ite (Primrec.eq.comp he (Primrec.const 4)) .fst
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0))
              (Nat.Partrec.Code.primrec₂_pair.comp hf hg)
              (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1))
                (Nat.Partrec.Code.primrec₂_comp.comp hf hg)
                (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2))
                  (Nat.Partrec.Code.primrec₂_prec.comp hf hg) hlast)))))))

set_option maxHeartbeats 800000 in
theorem pco15ToOrdinary_primrec : Primrec₂ pco15ToOrdinary := by
  apply Primrec.nat_strong_rec pco15ToOrdinary
    (Primrec.option_some.comp pco15OrdinaryStep_primrec).to₂
  intro q e
  let previous := (List.range e).map (pco15ToOrdinary q)
  have hstep : pco15OrdinaryStep q previous =
      (match pco14Head e with
      | .zero => Nat.Partrec.Code.zero
      | .succ => .succ
      | .left => .left
      | .right => .right
      | .oracle => q
      | .pair f g => .pair (previous[f]?.getD .zero) (previous[g]?.getD .zero)
      | .comp f g => .comp (previous[f]?.getD .zero) (previous[g]?.getD .zero)
      | .prec f g => .prec (previous[f]?.getD .zero) (previous[g]?.getD .zero)
      | .rfind f => .rfind' (previous[f]?.getD .zero)) := by
    simp only [pco15OrdinaryStep, previous, List.length_map, List.length_range]
    unfold pco14Head
    dsimp only
    split_ifs <;> simp_all only
  change some (pco15OrdinaryStep q previous) = some (pco15ToOrdinary q e)
  rw [hstep]
  congr 1
  have hs := pco14Head_smaller e
  cases hi : pco14Head e <;>
    have hc := pco14Code_of_head hi <;>
    simp only [hi] at hs <;>
    simp only [pco14Recode] at hc <;>
    subst e
  case zero => rw [pco15ToOrdinary, pco14Head_zero]
  case succ => rw [pco15ToOrdinary, pco14Head_succ]
  case left => rw [pco15ToOrdinary, pco14Head_left]
  case right => rw [pco15ToOrdinary, pco14Head_right]
  case oracle => rw [pco15ToOrdinary, pco14Head_oracle]
  case pair f g =>
    rw [pco15ToOrdinary, pco14Head_pair]
    simp [previous, List.getElem?_map, List.getElem?_range hs.1, List.getElem?_range hs.2]
  case comp f g =>
    rw [pco15ToOrdinary, pco14Head_comp]
    simp [previous, List.getElem?_map, List.getElem?_range hs.1, List.getElem?_range hs.2]
  case prec f g =>
    rw [pco15ToOrdinary, pco14Head_prec]
    simp [previous, List.getElem?_map, List.getElem?_range hs.1, List.getElem?_range hs.2]
  case rfind f =>
    rw [pco15ToOrdinary, pco14Head_rfind]
    simp [previous, List.getElem?_map, List.getElem?_range hs]

/-- A computable oracle supplies an inhabited, effective ordinary compiler with exact semantics. -/
theorem pco15Computable_compile (A : Nat → Bool) (hA : Computable A) :
    ∃ C : Nat → Nat.Partrec.Code, Primrec C ∧
      ∀ e n, Nat.Partrec.Code.eval (C e) n = pco14Eval A e n := by
  obtain ⟨q, hq⟩ := Nat.Partrec.Code.exists_code.mp (pco15OracleFn_partrec A hA)
  exact ⟨pco15ToOrdinary q,
    pco15ToOrdinary_primrec.comp (Primrec.const q) Primrec.id,
    pco15ToOrdinary_eval A q (fun n => congrFun hq n)⟩

end Bridge
end TreeCalculus

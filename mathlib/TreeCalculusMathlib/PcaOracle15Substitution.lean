/-
# Substituting actual oracle instructions

`pco15Subst` traverses the existing raw program decoder and replaces each
oracle instruction by a supplied raw program. `pco15Subst_eval` identifies
the whole partial result with the original oracle evaluation, including
undefinedness. The compiler's identity and composition laws are syntactic.

Not proved here. No complexity bound for compilation or evaluation, no
applicative morphism, and no geometric morphism is asserted in this module.
-/
import TreeCalculusMathlib.PcaOracleUniversal

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- Replace the oracle leaf in the existing instruction grammar. -/
def pco15Subst (q e : Nat) : Nat :=
  match h : pco14Head e with
  | .zero => pco14Zero
  | .succ => pco14Succ
  | .left => pco14Left
  | .right => pco14Right
  | .oracle => q
  | .pair f g => pco14Pair (pco15Subst q f) (pco15Subst q g)
  | .comp f g => pco14Comp (pco15Subst q f) (pco15Subst q g)
  | .prec f g => pco14Prec (pco15Subst q f) (pco15Subst q g)
  | .rfind f => pco14Rfind (pco15Subst q f)
termination_by e
decreasing_by
  all_goals
    have hs := pco14Head_smaller e
    simp only [h] at hs
    omega

@[simp] theorem pco15Subst_zero (q : Nat) : pco15Subst q pco14Zero = pco14Zero := by
  rw [pco15Subst, pco14Head_zero]

@[simp] theorem pco15Subst_succ (q : Nat) : pco15Subst q pco14Succ = pco14Succ := by
  rw [pco15Subst, pco14Head_succ]

@[simp] theorem pco15Subst_left (q : Nat) : pco15Subst q pco14Left = pco14Left := by
  rw [pco15Subst, pco14Head_left]

@[simp] theorem pco15Subst_right (q : Nat) : pco15Subst q pco14Right = pco14Right := by
  rw [pco15Subst, pco14Head_right]

@[simp] theorem pco15Subst_oracle (q : Nat) : pco15Subst q pco14Oracle = q := by
  rw [pco15Subst, pco14Head_oracle]

@[simp] theorem pco15Subst_pair (q f g : Nat) :
    pco15Subst q (pco14Pair f g) = pco14Pair (pco15Subst q f) (pco15Subst q g) := by
  rw [pco15Subst, pco14Head_pair]

@[simp] theorem pco15Subst_comp (q f g : Nat) :
    pco15Subst q (pco14Comp f g) = pco14Comp (pco15Subst q f) (pco15Subst q g) := by
  rw [pco15Subst, pco14Head_comp]

@[simp] theorem pco15Subst_prec (q f g : Nat) :
    pco15Subst q (pco14Prec f g) = pco14Prec (pco15Subst q f) (pco15Subst q g) := by
  rw [pco15Subst, pco14Head_prec]

@[simp] theorem pco15Subst_rfind (q f : Nat) :
    pco15Subst q (pco14Rfind f) = pco14Rfind (pco15Subst q f) := by
  rw [pco15Subst, pco14Head_rfind]

/-- Exact simulation of the independent operational semantics. -/
theorem pco15Subst_eval (A B : Nat → Bool) (q : Nat)
    (hq : ∀ n, pco14Eval B q n = pco14OracleFn A n) (e n : Nat) :
    pco14Eval B (pco15Subst q e) n = pco14Eval A e n := by
  induction e using Nat.strongRecOn generalizing n with
  | ind e ih =>
    have hs := pco14Head_smaller e
    cases hi : pco14Head e <;>
      have hc := pco14Code_of_head hi <;>
      simp only [hi] at hs <;>
      simp only [pco14Recode] at hc <;>
      subst e
    case zero => simp
    case succ => simp
    case left => simp
    case right => simp
    case oracle =>
      simpa only [pco15Subst_oracle, pco14Eval_oracle, pco14OracleFn] using hq n
    case pair f g =>
      rw [pco15Subst_pair, pco14Eval_pair, pco14Eval_pair,
        ih f hs.1 n, ih g hs.2 n]
    case comp f g =>
      rw [pco15Subst_comp, pco14Eval_comp, pco14Eval_comp, ih g hs.2 n,
        funext (ih f hs.1)]
    case prec f g =>
      simp only [pco15Subst_prec, pco14Eval_prec, Nat.unpaired, ih f hs.1, ih g hs.2]
    case rfind f =>
      simp only [pco15Subst_rfind, pco14Eval_rfind, ih f hs]

theorem pco15Subst_app_iff (A B : Nat → Bool) (q : Nat)
    (hq : ∀ n, pco14Eval B q n = pco14OracleFn A n) (e n r : Nat) :
    pco14App B (pco15Subst q e) n r ↔ pco14App A e n r := by
  rw [pco14App, pco14App, pco15Subst_eval A B q hq]

theorem pco15Subst_identity (e : Nat) : pco15Subst pco14Oracle e = e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    have hs := pco14Head_smaller e
    cases hi : pco14Head e <;>
      have hc := pco14Code_of_head hi <;>
      simp only [hi] at hs <;>
      simp only [pco14Recode] at hc <;>
      subst e
    case zero => simp
    case succ => simp
    case left => simp
    case right => simp
    case oracle => simp
    case pair f g => simp only [pco15Subst_pair, ih f hs.1, ih g hs.2]
    case comp f g => simp only [pco15Subst_comp, ih f hs.1, ih g hs.2]
    case prec f g => simp only [pco15Subst_prec, ih f hs.1, ih g hs.2]
    case rfind f => simp only [pco15Subst_rfind, ih f hs]

/-- Successive substitution replaces leaves of the supplied oracle program too. -/
theorem pco15Subst_composition (r q e : Nat) :
    pco15Subst r (pco15Subst q e) = pco15Subst (pco15Subst r q) e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    have hs := pco14Head_smaller e
    cases hi : pco14Head e <;>
      have hc := pco14Code_of_head hi <;>
      simp only [hi] at hs <;>
      simp only [pco14Recode] at hc <;>
      subst e
    case zero => simp
    case succ => simp
    case left => simp
    case right => simp
    case oracle => simp
    case pair f g => simp only [pco15Subst_pair, ih f hs.1, ih g hs.2]
    case comp f g => simp only [pco15Subst_comp, ih f hs.1, ih g hs.2]
    case prec f g => simp only [pco15Subst_prec, ih f hs.1, ih g hs.2]
    case rfind f => simp only [pco15Subst_rfind, ih f hs]

theorem pco15Subst_embed (q : Nat) (c : Nat.Partrec.Code) :
    pco15Subst q (pco14Embed c) = pco14Embed c := by
  induction c <;> simp [pco14Embed, *]

/-- A total finite-table step for the compiler, with no oracle inspection. -/
def pco15SubstStep (q : Nat) (previous : List Nat) : Nat :=
  let e := previous.length
  let m := (e - 5) / 4
  let f := (previous[m.unpair.1]?).getD 0
  let g := (previous[m.unpair.2]?).getD 0
  if e = 0 then pco14Zero else
  if e = 1 then pco14Succ else
  if e = 2 then pco14Left else
  if e = 3 then pco14Right else
  if e = 4 then q else
  if (e - 5) % 4 = 0 then pco14Pair f g else
  if (e - 5) % 4 = 1 then pco14Comp f g else
  if (e - 5) % 4 = 2 then pco14Prec f g else
    pco14Rfind ((previous[m]?).getD 0)

set_option maxHeartbeats 800000 in
theorem pco15SubstStep_primrec : Primrec₂ pco15SubstStep := by
  have he : Primrec (fun p : Nat × List Nat => p.2.length) :=
    Primrec.list_length.comp .snd
  have hm := Primrec.nat_div.comp
    (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4)
  have hf := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp .snd (Primrec.fst.comp (Primrec.unpair.comp hm)))
    (Primrec.const 0)
  have hg := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp .snd (Primrec.snd.comp (Primrec.unpair.comp hm)))
    (Primrec.const 0)
  have ht := Primrec.nat_mod.comp
    (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4)
  have hlast := pco14Rfind_primrec.comp (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp .snd hm) (Primrec.const 0))
  exact Primrec.ite (Primrec.eq.comp he (Primrec.const 0)) (Primrec.const pco14Zero)
    (Primrec.ite (Primrec.eq.comp he (Primrec.const 1)) (Primrec.const pco14Succ)
      (Primrec.ite (Primrec.eq.comp he (Primrec.const 2)) (Primrec.const pco14Left)
        (Primrec.ite (Primrec.eq.comp he (Primrec.const 3)) (Primrec.const pco14Right)
          (Primrec.ite (Primrec.eq.comp he (Primrec.const 4)) .fst
            (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0))
              (pco14Pair_primrec.comp hf hg)
              (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1))
                (pco14Comp_primrec.comp hf hg)
                (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2))
                  (pco14Prec_primrec.comp hf hg) hlast)))))))

set_option maxHeartbeats 800000 in
/-- Course-of-values compilation is ordinary primitive recursion on a finite list. -/
theorem pco15Subst_primrec : Primrec₂ pco15Subst := by
  apply Primrec.nat_strong_rec pco15Subst
    (Primrec.option_some.comp pco15SubstStep_primrec).to₂
  intro q e
  let previous := (List.range e).map (pco15Subst q)
  have hstep : pco15SubstStep q previous =
      (match pco14Head e with
      | .zero => pco14Zero
      | .succ => pco14Succ
      | .left => pco14Left
      | .right => pco14Right
      | .oracle => q
      | .pair f g => pco14Pair (previous[f]?.getD 0) (previous[g]?.getD 0)
      | .comp f g => pco14Comp (previous[f]?.getD 0) (previous[g]?.getD 0)
      | .prec f g => pco14Prec (previous[f]?.getD 0) (previous[g]?.getD 0)
      | .rfind f => pco14Rfind (previous[f]?.getD 0)) := by
    simp only [pco15SubstStep, previous, List.length_map, List.length_range]
    unfold pco14Head
    dsimp only
    split_ifs <;> simp_all only
  change some (pco15SubstStep q previous) = some (pco15Subst q e)
  rw [hstep]
  congr 1
  have hs := pco14Head_smaller e
  cases hi : pco14Head e <;>
    have hc := pco14Code_of_head hi <;>
    simp only [hi] at hs <;>
    simp only [pco14Recode] at hc <;>
    subst e
  case zero => simp
  case succ => simp
  case left => simp
  case right => simp
  case oracle => simp
  case pair f g =>
    simp [previous, List.getElem?_map, List.getElem?_range hs.1, List.getElem?_range hs.2]
  case comp f g =>
    simp [previous, List.getElem?_map, List.getElem?_range hs.1, List.getElem?_range hs.2]
  case prec f g =>
    simp [previous, List.getElem?_map, List.getElem?_range hs.1, List.getElem?_range hs.2]
  case rfind f =>
    simp [previous, List.getElem?_map, List.getElem?_range hs]

end Bridge
end TreeCalculus

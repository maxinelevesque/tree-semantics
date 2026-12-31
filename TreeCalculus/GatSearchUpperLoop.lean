/-
# Composing bounds for the proof-search loop

The candidate-list builder has an explicit bound in `GatSearchUpperEnum`. This
module composes it with a supplied uniform bound on one acceptance check. It
therefore isolates the remaining checker analysis without asserting that a
particular numerical checker bound has been proved.

* **`gsuAny_cost`**: if each acceptance check on `l` takes at most `c`
  first-order nodes, the loop takes at most `gsuAnyCost c l.length` nodes.
* **`gsuSearch_cost_of_check`**, **`gsuSearch_tree_cost_of_check`**: the
  corresponding conditional bounds for search, including list construction.

Not proved here. No concrete uniform bound `c` on `gpwAccF` is supplied; these
conditional results are not an unconditional running-time bound for proof
search or for the proof checker.
-/
import TreeCalculus.GatSearchUpperEnum

namespace TreeCalculus
namespace Gat

def gsuAnyCost (c : Nat) : Nat → Nat
  | 0 => 1000
  | n + 1 => gsuAnyCost c n + c + 1000

theorem gsuAny_cost (Ax kN s : Tree) (c : Nat) : ∀ l : List Tree,
    (∀ t ∈ l, Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
      (gtBool (gpwAccB Ax kN t s)) c) →
    Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork s (Tree.encEnv l)))] gpwAnyF
      (gtBool (l.any (fun t => gpwAccB Ax kN t s))) (gsuAnyCost c l.length)
  | [], _ => by simp only [List.length_nil, gsuAnyCost]; gc_run
  | t :: r, hc => by
    have ia := hc t (by simp)
    have ih := gsuAny_cost Ax kN s c r (by intro t ht; exact hc t (by simp [ht]))
    cases hb : gpwAccB Ax kN t s
    · rw [hb] at ia
      simp only [List.any_cons, hb, Bool.false_or, List.length_cons, gsuAnyCost]
      gc_run
    · rw [hb] at ia
      simp only [List.any_cons, hb, Bool.true_or, List.length_cons, gsuAnyCost]
      gc_run

theorem gsuSearch_cost_of_check (Ax kN s : Tree) (c : Nat)
    (hc : ∀ t ∈ gpwAll (gpwVal kN),
      Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
        (gtBool (gpwAccB Ax kN t s)) c) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork kN s)] gpwSearchF
      (gtBool (gpwSearch Ax (gpwVal kN) s))
      (gsuAllCost (gpwVal kN) kN + gsuAnyCost c (gsuCount (gpwVal kN)) + 1000) := by
  have iall := gsuAll_cost (gpwVal kN) kN rfl
  have iany := gsuAny_cost Ax kN s c (gpwAll (gpwVal kN)) hc
  rw [gsuAll_length] at iany
  have es : (gpwAll (gpwVal kN)).any (fun t => gpwAccB Ax kN t s) =
      gpwSearch Ax (gpwVal kN) s := by
    simp only [gpwSearch]
    congr 1
    funext t
    have h := gpwAccB_iff (Ax := Ax) (kN := kN) (t := t) (s := s)
    rw [Bool.eq_iff_iff, h]
    constructor
    · rintro ⟨c', hr, hle⟩
      simp [gpwAccept, gpwChk_of_R hr, hle]
    · intro ha
      cases hchk : gpwChk Ax .leaf t with
      | none => simp [gpwAccept, hchk] at ha
      | some p =>
        obtain ⟨s', c'⟩ := p
        simp only [gpwAccept, hchk, Bool.and_eq_true, decide_eq_true_eq] at ha
        obtain ⟨rfl, hle⟩ := ha
        exact ⟨c', gpwChk_iff.1 hchk, hle⟩
  rw [← es]
  gc_run

theorem gsuSearch_tree_cost_of_check {Ax kN s r : Tree} {m c : Nat}
    (hc : ∀ t ∈ gpwAll (gpwVal kN),
      Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
        (gtBool (gpwAccB Ax kN t s)) c)
    (h : Tree.EvalC gpwSearchT (.fork Ax (.fork kN s)) r m) :
    m ≤ 437 * (gsuAllCost (gpwVal kN) kN + gsuAnyCost c (gsuCount (gpwVal kN)) + 1000) + 18 := by
  obtain ⟨k, w, hr, hk⟩ := (gsuSearch_cost_of_check Ax kN s c hc).toRunC
  have hv : Tree.gcVarsLe 30 gpwSearchF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hr hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 20) (body := gpwSearchF) rfl hr
  obtain ⟨_, hm⟩ := Tree.EvalC.det h he
  subst m
  have hmul := Nat.mul_le_mul_left 437 hk
  omega

end Gat
end TreeCalculus

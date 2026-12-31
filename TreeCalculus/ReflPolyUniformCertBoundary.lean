/-
# Literal allowance, clock and all-rule boundary examples

**`rpu14All_boundary_admitted`** accepts the exact computed grade and
coefficient, without a strict inequality or descriptor-size side condition.
**`rpu14All_clock_exact`** runs the same interpreter's clock at precisely
C times the complete framed input size to degree d.
**`rpu14Backend_S_boundary`** executes a real S rule with its exact certified
copy allowance and four-rule clock; **`rpu14Backend_S_below`** proves the
same backend returns leaf with one fewer simulated rule.
**`rpu14Uniform_leaf_default`** rejects the invalid root in the actual full U_d.

Not proved here. The conservative sufficient source allowance is not
claimed to be the minimum possible runtime clock or copy allowance.
-/
import TreeCalculus.ReflPolyUniformCertAllExamples

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14All_boundary_admitted {ds : List RptDef} {ss : List RptSig} {ps : List Rpu14PeakSig}
    {f : Nat} {σ : RptSig} {p : Rpu14PeakSig}
    (hc : rptCheck ds=some ss) (hp : rpu14PeakCheck ds=some ps)
    (hσ : ss[f]?=some σ) (hpk : ps[f]?=some p) :
    ∃ certificate, ∀ x, rpu14UAccept rpu14AllRules (rpu14SourceGrade σ p)
      (rpu14VerticalInput certificate (rpu14DefsCode ds) (num f)
        (num (rpu14SourceCoefficient (rptProg ds) σ p)) (fxEntry (rptProg ds) f) x)=true := by
  obtain ⟨certificate,hn,ha⟩ := rpu14All_source_admitted hc hp hσ hpk (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨certificate,fun x => (ha x leaf).1⟩

theorem rpu14All_clock_exact (d C : Nat) (certificate source entry compiled x : Tree) :
    let n := rpu14VerticalInput certificate source entry (num C) compiled x
    Run (rpu14UProg rpu14AllRules d) [n] (rpu14UClockFO d 0)
      (num (C*(fork n (num C)).size^d)) := by
  let n := rpu14VerticalInput certificate source entry (num C) compiled x
  have h := rpu14UClock_run rpu14AllRules d (env:=[n]) (i:=0) rfl
  have hclock : rpu14UClockValue d n=C*(fork n (num C)).size^d := by
    change rpu14ClockCoefficient (fork n (num C))*(fork n (num C)).size^d=_
    rw [rpu14ClockCoefficient,rpu14ClockCount_num]
  rw [hclock] at h
  exact h

theorem rpu14Backend_S_boundary :
    Eval rpu14FullTree
      (fork (fork (num 4) (fork (num 2) (fork (fork (stem leaf) leaf) leaf))) leaf)
      (fork leaf (stem leaf)) := by
  have hb : Rpu14Bounded 2 (fork (stem leaf) leaf) leaf (fork leaf (stem leaf)) 4 :=
    .s (by decide) (.leaf leaf) (.leaf leaf) (.stem leaf (stem leaf))
  exact rpu14Full_eval hb (Nat.le_refl _) leaf

theorem rpu14Backend_S_below :
    Eval rpu14FullTree
      (fork (fork (num 3) (fork (num 2) (fork (fork (stem leaf) leaf) leaf))) leaf) leaf := by
  have hf := rpu14FullFold_run 3 2 (fork (stem leaf) leaf) leaf leaf
  change Run rpu14FullProg
    [fork (fork (num 3) (fork (num 2) (fork (fork (stem leaf) leaf) leaf))) leaf]
    (rptFoldBody 8 7 6 6 .keep .keep .keep)
    (rpu14FullActive (stem leaf) (stem leaf) leaf) at hf
  apply (rpt_eval_iff rpu14Full_checked
    (show rpu14FullDefs[9]?=some (.plain rpu14FullOutFO) from rfl) _ _).1
  exact .caseFork (.var rfl) (.caseFork (.call (.fork (.var rfl) .leaf) rfl hf) .leaf)

theorem rpu14All_leaf_rejected (d : Nat) : rpu14UAccept rpu14AllRules d leaf=false := by
  have hr : (rpu14URootPred d).value leaf=false := by
    cases he : (rpu14URootPred d).value leaf with
    | false => rfl
    | true =>
      obtain ⟨payload,hp⟩ := ((rpu14URoot_binding d leaf).mp he).2.1
      cases hp
  simp only [rpu14UAccept,hr,Bool.and_false]

theorem rpu14Uniform_leaf_default (d : Nat) (s : Tree) : Eval (rpu14Uniform d) (fork leaf s) leaf :=
  rpu14Uniform_invalid (rpu14All_leaf_rejected d) s

end Tree
end TreeCalculus

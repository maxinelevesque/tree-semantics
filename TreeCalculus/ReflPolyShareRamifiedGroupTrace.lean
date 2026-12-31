/-
# Complete local traces for simultaneous and composed groups

The expression bound is extracted from syntax. The parameter B prices an
earlier-group activation; it is discharged by induction on the module in
the whole-program theorem. A child component trace has zero residual in
the shared child cover, however often the component is demanded.

**`rps14GroupExpr_segment`** constructs the actual compiled expression trace
with a syntax-derived residual budget, assuming the shared child cover and
uniform earlier-tier activation bound. The complete safe argument and
enclosing function table remain in every application key.

Not proved here. The lower-tier bound B and shared child trace cover remain
explicit local premises in this module. The whole-program tier induction
that discharges them is in RamifiedTiers; these local lemmas alone do not
establish a checked-program runtime bound.
-/
import TreeCalculus.ReflPolyShareRamifiedGroups

namespace TreeCalculus
namespace Tree

/-- A polynomial expression in the earlier-tier activation bound B. -/
def rps14GroupExprBudget (F B : Nat) : rps14GroupExpr → Nat → Nat
  | .normal, K => 14*K+17
  | .safe, K => 14*K+17
  | .leaf, _ => 1
  | .stem e, K => rps14GroupExprBudget F B e K+9
  | .fork a b, K => rps14GroupExprBudget F B a K+rps14GroupExprBudget F B b K+17
  | .peek e a b c, K => rps14GroupExprBudget F B e K+rps14GroupExprBudget F B a K+
      rps14GroupExprBudget F B b (K+1)+rps14GroupExprBudget F B c (K+2)+425
  | .recur _ _ _, K => 28*K+214+F
  | .lower _ _ a, K => rps14GroupExprBudget F B a K+B+14*K+197+F

/-- Complete trace coverage of the actual compiler, with immutable full
child keys and with all lower-tier applications included in the residual. -/
theorem rps14GroupExpr_segment {P : List FO} {m base B : Nat}
    {p : rps14Phase} {e : rps14GroupExpr} (h : rps14GroupCheckE m base p e=true)
    {n s l r : Tree} {R : Bool → Nat → Tree → Tree} {L : Nat → Tree → Tree → Tree}
    {C : List (Tree × Tree)}
    (hR : ∀ side i, rps14Allowed p side=true → i<m → ∃ body,
      P[base+i]?=some body ∧
      rps14Segment (comp body) (.fork (fxCompile P) (encEnv [.fork (if side then r else l) s]))
        (R side i s) C 0)
    (hL : ∀ f, f<base → ∀ slot, rps14NormalAllowed p slot=true → ∀ z, ∃ body,
      P[f]?=some body ∧
      rps14Segment (comp body) (.fork (fxCompile P) (encEnv [.fork (rps14NormalValue n l r slot) z]))
        (L f (rps14NormalValue n l r slot) z) C B)
    {env : List Tree} {ni si li ri K : Nat}
    (hn : env[ni]?=some n) (hs : env[si]?=some s)
    (hl : env[li]?=some l) (hr : env[ri]?=some r)
    (hni : ni ≤ K) (hsi : si ≤ K) (hli : li ≤ K) (hri : ri ≤ K) :
    rps14Segment (comp (rps14GroupExprFO base ni si li ri e)) (.fork (fxCompile P) (encEnv env))
      (rps14GroupExprValue n s l r R L e) C (rps14GroupExprBudget (base+m) B e K) := by
  cases e with
  | normal => exact rps14Segment_mono (by simp only [rps14GroupExprBudget]; omega) (rps14Segment_var P hn C)
  | safe => exact rps14Segment_mono (by simp only [rps14GroupExprBudget]; omega) (rps14Segment_var P hs C)
  | leaf => exact rps14Segment_primitive (EvalC.k .leaf _) C
  | stem e => exact rps14Segment_stem (rps14GroupExpr_segment (e := e) h hR hL hn hs hl hr hni hsi hli hri)
  | fork a b =>
    have hh : rps14GroupCheckE m base p a=true ∧ rps14GroupCheckE m base p b=true := by
      simpa only [rps14GroupCheckE,Bool.and_eq_true] using h
    exact rps14Segment_fork (rps14GroupExpr_segment hh.1 hR hL hn hs hl hr hni hsi hli hri)
      (rps14GroupExpr_segment hh.2 hR hL hn hs hl hr hni hsi hli hri)
  | recur side i arg =>
    have hh : rps14Allowed p side=true ∧ i<m ∧ arg=rps14GroupExpr.safe := by
      simpa only [rps14GroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    obtain ⟨ha,hi,he⟩ := hh
    subst arg
    have hchild : env[if side then ri else li]?=some (if side then r else l) := by cases side <;> assumption
    have hidx : (if side then ri else li) ≤ K := by cases side <;> assumption
    obtain ⟨body,hbody,hc⟩ := hR side i ha hi
    have hp := rps14Segment_fork (rps14Segment_var P hchild C) (rps14Segment_var P hs C)
    exact rps14Segment_mono (by simp only [rps14GroupExprBudget]; omega) (rps14Segment_call hbody hp hc)
  | lower f slot arg =>
    have hh : f<base ∧ rps14NormalAllowed p slot=true ∧ rps14GroupCheckE m base p arg=true := by
      simpa only [rps14GroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    obtain ⟨hf,hslot,ha⟩ := hh
    have harg := rps14GroupExpr_segment ha hR hL hn hs hl hr hni hsi hli hri
    obtain ⟨body,hbody,hc⟩ := hL f hf slot hslot (rps14GroupExprValue n s l r R L arg)
    have hproj : env[rps14NormalIndex ni li ri slot]?=some (rps14NormalValue n l r slot) := by
      cases slot <;> assumption
    have hidx : rps14NormalIndex ni li ri slot ≤ K := by cases slot <;> assumption
    have hp := rps14Segment_fork (rps14Segment_var P hproj C) harg
    exact rps14Segment_mono (by simp only [rps14GroupExprBudget]; omega) (rps14Segment_call hbody hp hc)
  | peek e a b c =>
    have he : rps14GroupCheckE m base p e=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    have ha : rps14GroupCheckE m base p a=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    have hb : rps14GroupCheckE m base p b=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    have hc : rps14GroupCheckE m base p c=true := by simp only [rps14GroupCheckE,Bool.and_eq_true] at h; simp_all
    have hE := rps14GroupExpr_segment he hR hL hn hs hl hr hni hsi hli hri
    cases hv : rps14GroupExprValue n s l r R L e with
    | leaf =>
      simp only [rps14GroupExprValue,hv]
      have hA := rps14GroupExpr_segment ha hR hL hn hs hl hr hni hsi hli hri
      have ht := rps14Segment_caseLeaf
        (e1 := rps14GroupExprFO base (ni+1) (si+1) (li+1) (ri+1) b)
        (e2 := rps14GroupExprFO base (ni+2) (si+2) (li+2) (ri+2) c)
        (by simpa only [hv] using hE) hA
      exact rps14Segment_mono (by simp only [rps14GroupExprBudget]; omega) ht
    | stem u =>
      simp only [rps14GroupExprValue,hv]
      have hB := rps14GroupExpr_segment hb hR hL
        (env := u::env) (ni := ni+1) (si := si+1) (li := li+1) (ri := ri+1) (K := K+1)
        (by simpa using hn) (by simpa using hs) (by simpa using hl) (by simpa using hr)
        (by omega) (by omega) (by omega) (by omega)
      have ht := rps14Segment_caseStem (e0 := rps14GroupExprFO base ni si li ri a)
        (e2 := rps14GroupExprFO base (ni+2) (si+2) (li+2) (ri+2) c)
        (by simpa only [hv] using hE) hB
      exact rps14Segment_mono (by simp only [rps14GroupExprBudget]; omega) ht
    | fork u v =>
      simp only [rps14GroupExprValue,hv]
      have hC := rps14GroupExpr_segment hc hR hL
        (env := v::u::env) (ni := ni+2) (si := si+2) (li := li+2) (ri := ri+2) (K := K+2)
        (by simpa using hn) (by simpa using hs) (by simpa using hl) (by simpa using hr)
        (by omega) (by omega) (by omega) (by omega)
      have ht := rps14Segment_caseFork (e0 := rps14GroupExprFO base ni si li ri a)
        (e1 := rps14GroupExprFO base (ni+1) (si+1) (li+1) (ri+1) b)
        (by simpa only [hv] using hE) hC
      exact rps14Segment_mono (by simp only [rps14GroupExprBudget]; omega) ht
termination_by e

/-- One component's residual, with lower-tier executions charged in full. -/
def rps14GroupBodyBudget (F B : Nat) (d : rps14GroupDef) : Nat :=
  898+rps14GroupExprBudget F B d.zero 1+
    rps14GroupExprBudget F B d.unary 2+rps14GroupExprBudget F B d.binary 3

end Tree
end TreeCalculus

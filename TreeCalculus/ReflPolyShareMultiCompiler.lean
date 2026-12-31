/-
# Literal tuple projection and immutable coordinate update

**`rps14MultiNth_segment`**: the actual FO compiler projects coordinate i
with local residual bounded by the source-expression residual plus 500*(i+1).
**`rps14MultiUpdate_segment`**: the literal FO program replaces exactly one
coordinate, retaining every other root and the complete remaining tuple;
its residual is extracted from indices by rps14MultiUpdateBudget.

Not proved here. These are reusable compiler lemmas for arbitrary-arity
normal tuples. A general checked arbitrary-arity recursive expression language
and its whole-program memo theorem are not supplied by these local lemmas.
-/
import TreeCalculus.ReflPolyShareMultiTuple

namespace TreeCalculus
namespace Tree

/-- Bounded tuple-spine inspection, never traversal of a coordinate tree. -/
def rps14MultiNthFO : Nat → FO → FO
  | 0,e => .case e .leaf .leaf (.var 1)
  | i+1,e => .case e .leaf .leaf (rps14MultiNthFO i (.var 0))

theorem rps14MultiNth_segment {P : List FO} {env ns : List Tree} {e : FO}
    {i n : Nat} {t : Tree} {C : List (Tree × Tree)}
    (he : rps14Segment (comp e) (.fork (fxCompile P) (encEnv env)) (encEnv ns) C n)
    (hi : ns[i]?=some t) :
    rps14Segment (comp (rps14MultiNthFO i e)) (.fork (fxCompile P) (encEnv env)) t C (n+500*(i+1)) := by
  induction i generalizing env ns e n with
  | zero =>
    cases ns with
    | nil => cases hi
    | cons u us =>
      have ht : u=t := by simpa using hi
      subst u
      have hv := rps14Segment_var P (env := encEnv us::t::env) (i := 1) (t := t) rfl C
      exact rps14Segment_mono (by omega) (rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf) he hv)
  | succ i ih =>
    cases ns with
    | nil => cases hi
    | cons u us =>
      have hi' : us[i]?=some t := by simpa using hi
      have hv := rps14Segment_var P (env := encEnv us::u::env) (i := 0) (t := encEnv us) rfl C
      have ht := ih hv hi'
      exact rps14Segment_mono (by omega) (rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf) he ht)

/-- Rebuild only the tuple-spine prefix. The selected replacement is an
existing child root; all other coordinate trees and the tail remain opaque. -/
def rps14MultiUpdateFO : Nat → Nat → Nat → FO
  | 0,ti,ui => .case (.var ti) .leaf .leaf (.fork (.var (ui+2)) (.var 0))
  | i+1,ti,ui => .case (.var ti) .leaf .leaf
      (.fork (.var 1) (rps14MultiUpdateFO i 0 (ui+2)))

def rps14MultiUpdateBudget : Nat → Nat → Nat → Nat
  | 0,ti,ui => 14*ti+14*ui+600
  | i+1,ti,ui => 14*ti+1000+rps14MultiUpdateBudget i 0 (ui+2)

/-- Every compiled tuple-update application is priced, independently of the
sizes of all coordinate values, safe roots and any expanded result tree. -/
theorem rps14MultiUpdate_segment {P : List FO} {env ns : List Tree}
    {i ti ui : Nat} {u t : Tree} {C : List (Tree × Tree)}
    (ht : env[ti]?=some (encEnv ns)) (hu : env[ui]?=some u) (hi : ns[i]?=some t) :
    rps14Segment (comp (rps14MultiUpdateFO i ti ui)) (.fork (fxCompile P) (encEnv env))
      (encEnv (rps14MultiReplace ns i u)) C (rps14MultiUpdateBudget i ti ui) := by
  induction i generalizing env ns ti ui with
  | zero =>
    cases ns with
    | nil => cases hi
    | cons v vs =>
      have hnew := rps14Segment_var P (env := encEnv vs::v::env) (i := ui+2) (t := u) (by simpa using hu) C
      have htail := rps14Segment_var P (env := encEnv vs::v::env) (i := 0) (t := encEnv vs) rfl C
      have htuple := rps14Segment_var P ht C
      exact rps14Segment_mono (by simp only [rps14MultiUpdateBudget]; omega)
        (rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf) htuple (rps14Segment_fork hnew htail))
  | succ i ih =>
    cases ns with
    | nil => cases hi
    | cons v vs =>
      have hi' : vs[i]?=some t := by simpa using hi
      have hrec := ih (env := encEnv vs::v::env) (ti := 0) (ui := ui+2) rfl (by simpa using hu) hi'
      have hhead := rps14Segment_var P (env := encEnv vs::v::env) (i := 1) (t := v) rfl C
      have htuple := rps14Segment_var P ht C
      exact rps14Segment_mono (by simp only [rps14MultiUpdateBudget]; omega)
        (rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf) htuple (rps14Segment_fork hhead hrec))

/-- Projection code is well scoped independently of tuple contents. -/
theorem rps14MultiNth_wfe {F k : Nat} (i : Nat) (e : FO) (he : WFE F e k) :
    WFE F (rps14MultiNthFO i e) k := by
  induction i generalizing k e with
  | zero => exact ⟨he,trivial,trivial,by change (1:Nat)<k+2; omega⟩
  | succ i ih => exact ⟨he,trivial,trivial,ih (.var 0) (by change (0:Nat)<k+2; omega)⟩

/-- Coordinate updates retain all original tuple and replacement bindings. -/
theorem rps14MultiUpdate_wfe {F k : Nat} (i ti ui : Nat) (ht : ti<k) (hu : ui<k) :
    WFE F (rps14MultiUpdateFO i ti ui) k := by
  induction i generalizing k ti ui with
  | zero => exact ⟨ht,trivial,trivial,by change ui+2<k+2; omega,by change (0:Nat)<k+2; omega⟩
  | succ i ih => exact ⟨ht,trivial,trivial,by change (1:Nat)<k+2; omega,
      ih 0 (ui+2) (by omega) (by omega)⟩

end Tree
end TreeCalculus

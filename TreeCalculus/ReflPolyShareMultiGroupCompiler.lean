/-
# Complete local compiler traces for the combined group language

**`rps14MultiGroupExpr_segment`** prices every actual application of the
literal offset compiler, including projection vectors, coordinate updates,
argument packaging and table selection. Repeated child-component calls use
the same full normal tuple and safe root. **`rps14MultiGroupBody_segment`**
includes the actual entry-body argument wrapper.

Not proved here. Child trace covers and a uniform earlier-tier bound B are
explicit local premises. Whole-group and module induction must derive them;
they are not accepted as checker annotations or final runtime assumptions.
-/
import TreeCalculus.ReflPolyShareMultiGroupFinite

namespace TreeCalculus
namespace Tree

def rps14MultiGroupProjectBudget (ti : Nat) : List Nat → Nat
  | [] => 1
  | i::π => 14*ti+17+500*(i+1)+rps14MultiGroupProjectBudget ti π+17

def rps14MultiGroupCallBudget (F i ti si ui : Nat) : Nat :=
  rps14MultiUpdateBudget i ti ui+14*si+197+F

def rps14MultiGroupExprBudget (F B : Nat) : rps14MultiGroupExpr → Nat → Nat → Nat
  | .normal i,ti,_ => 14*ti+17+500*(i+1)
  | .safe,_,si => 14*si+17
  | .leaf,_,_ => 1
  | .stem e,ti,si => rps14MultiGroupExprBudget F B e ti si+9
  | .fork e f,ti,si => rps14MultiGroupExprBudget F B e ti si+rps14MultiGroupExprBudget F B f ti si+17
  | .peek e f g h,ti,si => rps14MultiGroupExprBudget F B e ti si+rps14MultiGroupExprBudget F B f ti si+
      rps14MultiGroupExprBudget F B g (ti+1) (si+1)+rps14MultiGroupExprBudget F B h (ti+2) (si+2)+425
  | .coordinate i _ _,ti,si => 14*ti+17+500*(i+1)+(14*si+17)+
      rps14MultiGroupCallBudget F i (ti+1) (si+1) 0+
      rps14MultiGroupCallBudget F i (ti+2) (si+2) 1+
      rps14MultiGroupCallBudget F i (ti+2) (si+2) 0+17+425
  | .lower _ π arg,ti,si => rps14MultiGroupExprBudget F B arg ti si+
      rps14MultiGroupProjectBudget ti π+B+F+180

def rps14MultiGroupBodyBudget (F B : Nat) (e : rps14MultiGroupExpr) : Nat :=
  rps14MultiGroupExprBudget F B e 1 0+442

theorem rps14MultiGroupProject_segment {P : List FO} {env ns : List Tree} {ti : Nat}
    (π : List Nat) {C : List (Tree × Tree)} (ht : env[ti]?=some (encEnv ns))
    (hπ : ∀ i ∈ π, i<ns.length) :
    rps14Segment (comp (rps14MultiGroupProjectFO ti π)) (.fork (fxCompile P) (encEnv env))
      (encEnv (rps14MultiGroupProject ns π)) C (rps14MultiGroupProjectBudget ti π) := by
  induction π with
  | nil => exact rps14Segment_primitive (EvalC.k .leaf _) C
  | cons i π ih =>
    have hget := List.getElem?_eq_getElem (hπ i (by simp))
    have hi := rps14MultiNth_segment (rps14Segment_var P ht C) hget
    have hs := ih (fun j hj => hπ j (List.mem_cons.2 (Or.inr hj)))
    simpa only [rps14MultiGroupProjectFO,rps14MultiGroupProject,rps14MultiGroupProjectBudget,
      List.map_cons,encEnv,hget,Option.getD_some] using rps14Segment_fork hi hs

theorem rps14MultiGroupCall_segment {P : List FO} {body : FO} {f F : Nat}
    (hf : P[f]?=some body) (hF : f ≤ F)
    {env ns : List Tree} {i ti si ui : Nat} {u t s r : Tree} {C : List (Tree × Tree)}
    (ht : env[ti]?=some (encEnv ns)) (hs : env[si]?=some s) (hu : env[ui]?=some u) (hi : ns[i]?=some t)
    (hc : rps14Segment (comp body) (.fork (fxCompile P)
      (encEnv [.fork (encEnv (rps14MultiReplace ns i u)) s])) r C 0) :
    rps14Segment (comp (rps14MultiGroupCallFO f i ti si ui)) (.fork (fxCompile P) (encEnv env)) r C
      (rps14MultiGroupCallBudget F i ti si ui) := by
  have hp := rps14Segment_fork (rps14MultiUpdate_segment (P := P) (C := C) ht hu hi) (rps14Segment_var P hs C)
  exact rps14Segment_mono (by simp only [rps14MultiGroupCallBudget]; omega) (rps14Segment_call hf hp hc)

theorem rps14MultiGroupExpr_segment {P : List FO} {a m base B : Nat} {arity : Nat → Nat}
    {e : rps14MultiGroupExpr} (he : rps14MultiGroupCheckE a m base arity e=true)
    {ns env : List Tree} (hlen : ns.length=a) {s : Tree} {R : rps14MultiGroupRec ns}
    {L : Nat → List Tree → Tree → Tree} {C : List (Tree × Tree)}
    (hR : ∀ j, j<m → ∀ i t (hi : ns[i]?=some t) u (hu : u ∈ rps14MultiChildren t), ∃ body,
      P[base+j]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (encEnv (rps14MultiReplace ns i u)) s])) (R j i u ⟨t,hi,hu⟩ s) C 0)
    (hL : ∀ f, f<base → ∀ π : List Nat, π.length=arity f → (∀ i ∈ π, i<ns.length) → ∀ z, ∃ body,
      P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (encEnv (rps14MultiGroupProject ns π)) z])) (L f (rps14MultiGroupProject ns π) z) C B)
    {ti si : Nat} (ht : env[ti]?=some (encEnv ns)) (hs : env[si]?=some s) :
    rps14Segment (comp (rps14MultiGroupExprFO base ti si e)) (.fork (fxCompile P) (encEnv env))
      (rps14MultiGroupExprValue ns s R L e) C (rps14MultiGroupExprBudget (base+m) B e ti si) := by
  cases e with
  | normal i =>
    have hi : i<ns.length := by have hh : i<a := of_decide_eq_true he; omega
    have hget := List.getElem?_eq_getElem hi
    simpa only [rps14MultiGroupExprValue,rps14MultiGroupExprFO,rps14MultiGroupExprBudget,hget,Option.getD_some] using
      rps14MultiNth_segment (rps14Segment_var P ht C) hget
  | safe => exact rps14Segment_var P hs C
  | leaf => exact rps14Segment_primitive (EvalC.k .leaf _) C
  | stem e => exact rps14Segment_stem (rps14MultiGroupExpr_segment (e := e) he hlen hR hL ht hs)
  | fork e f =>
    have hh : rps14MultiGroupCheckE a m base arity e=true ∧ rps14MultiGroupCheckE a m base arity f=true := by
      simpa only [rps14MultiGroupCheckE,Bool.and_eq_true] using he
    exact rps14Segment_fork (rps14MultiGroupExpr_segment hh.1 hlen hR hL ht hs)
      (rps14MultiGroupExpr_segment hh.2 hlen hR hL ht hs)
  | coordinate i j arg =>
    have hh : i<a ∧ j<m ∧ arg=rps14MultiGroupExpr.safe := by
      simpa only [rps14MultiGroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using he
    obtain ⟨hi,hj,ha⟩ := hh
    subst arg
    have hil : i<ns.length := by omega
    simp only [rps14MultiGroupExprValue,rps14MultiGroupExprFO,rps14MultiGroupExprBudget]
    split
    next hnone =>
      have hsome := List.getElem?_eq_getElem hil
      rw [hnone] at hsome
      cases hsome
    next hget =>
      have hn := rps14MultiNth_segment (rps14Segment_var P ht C) hget
      have hc := rps14Segment_caseLeaf
        (e1 := rps14MultiGroupCallFO (base+j) i (ti+1) (si+1) 0)
        (e2 := .fork (rps14MultiGroupCallFO (base+j) i (ti+2) (si+2) 1)
          (rps14MultiGroupCallFO (base+j) i (ti+2) (si+2) 0)) hn (rps14Segment_var P hs C)
      exact rps14Segment_mono (by omega) hc
    next u hget =>
      have hn := rps14MultiNth_segment (rps14Segment_var P ht C) hget
      obtain ⟨body,hbody,hchild⟩ := hR j hj i (.stem u) hget u (by simp [rps14MultiChildren])
      have hc := rps14MultiGroupCall_segment hbody (F := base+m) (by omega)
        (env := u::env) (i := i) (ti := ti+1) (si := si+1) (ui := 0)
        (by simpa using ht) (by simpa using hs) rfl hget hchild
      have hcase := rps14Segment_caseStem (e0 := .var si)
        (e2 := .fork (rps14MultiGroupCallFO (base+j) i (ti+2) (si+2) 1)
          (rps14MultiGroupCallFO (base+j) i (ti+2) (si+2) 0)) hn hc
      exact rps14Segment_mono (by omega) hcase
    next u v hget =>
      have hn := rps14MultiNth_segment (rps14Segment_var P ht C) hget
      obtain ⟨bu,hbu,hu⟩ := hR j hj i (.fork u v) hget u (by simp [rps14MultiChildren])
      obtain ⟨bv,hbv,hv⟩ := hR j hj i (.fork u v) hget v (by simp [rps14MultiChildren])
      have hcu := rps14MultiGroupCall_segment hbu (F := base+m) (by omega)
        (env := v::u::env) (i := i) (ti := ti+2) (si := si+2) (ui := 1)
        (by simpa using ht) (by simpa using hs) rfl hget hu
      have hcv := rps14MultiGroupCall_segment hbv (F := base+m) (by omega)
        (env := v::u::env) (i := i) (ti := ti+2) (si := si+2) (ui := 0)
        (by simpa using ht) (by simpa using hs) rfl hget hv
      have hcase := rps14Segment_caseFork (e0 := .var si)
        (e1 := rps14MultiGroupCallFO (base+j) i (ti+1) (si+1) 0) hn (rps14Segment_fork hcu hcv)
      exact rps14Segment_mono (by omega) hcase
  | lower f π arg =>
    have hh : f<base ∧ π.length=arity f ∧ π.all (fun i => decide (i<a))=true ∧
        rps14MultiGroupCheckE a m base arity arg=true := by
      simpa only [rps14MultiGroupCheckE,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using he
    obtain ⟨hf,hπlen,hπall,harg⟩ := hh
    have hπ : ∀ i ∈ π, i<ns.length := by
      intro i hi
      have hh : i<a := of_decide_eq_true (List.all_eq_true.1 hπall i hi)
      omega
    have ha := rps14MultiGroupExpr_segment harg hlen hR hL ht hs
    have hp := rps14MultiGroupProject_segment (P := P) (C := C) π ht hπ
    obtain ⟨body,hbody,hc⟩ := hL f hf π hπlen hπ (rps14MultiGroupExprValue ns s R L arg)
    have hcall := rps14Segment_call hbody (rps14Segment_fork hp ha) hc
    exact rps14Segment_mono (by simp only [rps14MultiGroupExprBudget]; omega) hcall
  | peek e f g h =>
    have hE : rps14MultiGroupCheckE a m base arity e=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    have hF : rps14MultiGroupCheckE a m base arity f=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    have hG : rps14MultiGroupCheckE a m base arity g=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    have hH : rps14MultiGroupCheckE a m base arity h=true := by simp only [rps14MultiGroupCheckE,Bool.and_eq_true] at he; simp_all
    have hscr := rps14MultiGroupExpr_segment hE hlen hR hL ht hs
    cases hv : rps14MultiGroupExprValue ns s R L e with
    | leaf =>
      simp only [rps14MultiGroupExprValue,hv]
      have hb := rps14MultiGroupExpr_segment hF hlen hR hL ht hs
      have hc := rps14Segment_caseLeaf (e1 := rps14MultiGroupExprFO base (ti+1) (si+1) g)
        (e2 := rps14MultiGroupExprFO base (ti+2) (si+2) h) (by simpa only [hv] using hscr) hb
      exact rps14Segment_mono (by simp only [rps14MultiGroupExprBudget]; omega) hc
    | stem u =>
      simp only [rps14MultiGroupExprValue,hv]
      have hb := rps14MultiGroupExpr_segment hG hlen hR hL (env := u::env) (ti := ti+1) (si := si+1)
        (by simpa using ht) (by simpa using hs)
      have hc := rps14Segment_caseStem (e0 := rps14MultiGroupExprFO base ti si f)
        (e2 := rps14MultiGroupExprFO base (ti+2) (si+2) h) (by simpa only [hv] using hscr) hb
      exact rps14Segment_mono (by simp only [rps14MultiGroupExprBudget]; omega) hc
    | fork u v =>
      simp only [rps14MultiGroupExprValue,hv]
      have hb := rps14MultiGroupExpr_segment hH hlen hR hL (env := v::u::env) (ti := ti+2) (si := si+2)
        (by simpa using ht) (by simpa using hs)
      have hc := rps14Segment_caseFork (e0 := rps14MultiGroupExprFO base ti si f)
        (e1 := rps14MultiGroupExprFO base (ti+1) (si+1) g) (by simpa only [hv] using hscr) hb
      exact rps14Segment_mono (by simp only [rps14MultiGroupExprBudget]; omega) hc
termination_by e

theorem rps14MultiGroupBody_segment {P : List FO} (es : List rps14MultiGroupExpr)
    (a base B : Nat) (arity : Nat → Nat) (L : Nat → List Tree → Tree → Tree)
    (e : rps14MultiGroupExpr) (he : rps14MultiGroupCheckE a es.length base arity e=true)
    (ns : List Tree) (hlen : ns.length=a) (s : Tree) (C : List (Tree × Tree))
    (hR : ∀ j, j<es.length → ∀ i t (hi : ns[i]?=some t) u (hu : u ∈ rps14MultiChildren t), ∃ body,
      P[base+j]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (encEnv (rps14MultiReplace ns i u)) s]))
        ((rps14MultiGroupValues es L (rps14MultiReplace ns i u) s)[j]?.getD .leaf) C 0)
    (hL : ∀ f, f<base → ∀ π : List Nat, π.length=arity f → (∀ i ∈ π, i<ns.length) → ∀ z, ∃ body,
      P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (encEnv (rps14MultiGroupProject ns π)) z])) (L f (rps14MultiGroupProject ns π) z) C B) :
    rps14Segment (comp (rps14MultiGroupBody base e)) (.fork (fxCompile P)
      (encEnv [.fork (encEnv ns) s])) (rps14MultiGroupResult es L ns s e) C
        (rps14MultiGroupBodyBudget (base+es.length) B e) := by
  have hbody := rps14MultiGroupExpr_segment he hlen
    (R := fun j i u _ z => (rps14MultiGroupValues es L (rps14MultiReplace ns i u) z)[j]?.getD .leaf)
    (L := L) hR hL
    (env := [s,encEnv ns,.fork (encEnv ns) s]) (ti := 1) (si := 0) rfl rfl
  have ht := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
    (rps14Segment_var P (env := [.fork (encEnv ns) s]) (i := 0) (t := .fork (encEnv ns) s) rfl C) hbody
  exact rps14Segment_mono (by simp only [rps14MultiGroupBodyBudget]; omega) ht

end Tree
end TreeCalculus

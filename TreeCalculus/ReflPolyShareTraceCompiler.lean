/-
# Local trace covers for the literal first-order compiler

A segment retains an actual strict application trace and bounds only the
residual pairs outside its designated child cover. All pairs contain the
entire function and argument trees. **`rps14Segment_lam`** charges every
bracket-abstraction application; its overhead is the compiler's actual
static overhead. Composition of segments adds residual keys, while repeated
uses of the same child cover reuse that complete family.

Not proved here. These are local compiler lemmas, not an assumed source-level
cost semantics. A checked program still needs to derive its finite family
of child covers and bound all activations. Lookup, hashing, allocation and
expanded output serialization are not measured by the dispatch count [disp].
-/
import TreeCalculus.ReflPolyShareTrace

namespace TreeCalculus
namespace Tree
open Expr

/-- An actual trace with a bounded residual outside a complete child cover. -/
def rps14Segment (a b r : Tree) (C : List (Tree × Tree)) (w : Nat) : Prop :=
  ∃ L R, rps14Trace a b r L ∧ (∀ q ∈ L, q ∈ C++R) ∧ R.length ≤ w

theorem rps14Segment_mono {a b r : Tree} {C : List (Tree × Tree)} {u w : Nat}
    (hu : u ≤ w) (h : rps14Segment a b r C u) : rps14Segment a b r C w := by
  obtain ⟨L,R,ht,hc,hw⟩ := h
  exact ⟨L,R,ht,hc,Nat.le_trans hw hu⟩

/-- A finite primitive's actual full trace pays for every local application. -/
theorem rps14Segment_primitive {a b r : Tree} {n : Nat} (h : EvalC a b r n)
    (C : List (Tree × Tree)) : rps14Segment a b r C n := by
  obtain ⟨L,ht,hl⟩ := rps14Trace_of_evalC h
  exact ⟨L,L,ht,fun q hq => List.mem_append_right _ hq,by omega⟩

/-- A known child trace itself has zero residual cost. -/
theorem rps14Segment_child {a b r : Tree} {C : List (Tree × Tree)}
    (h : rps14Trace a b r C) : rps14Segment a b r C 0 :=
  ⟨C,[],h,by simpa,by simp⟩

/-- Every segment supplies a genuine terminating compiled execution. -/
theorem rps14Segment_eval {a b r : Tree} {C : List (Tree × Tree)} {w : Nat}
    (h : rps14Segment a b r C w) : ∃ n, EvalC a b r n := by
  obtain ⟨L,R,ht,_,_⟩ := h
  exact ⟨_,rps14Trace_evalC ht⟩

/-- S dispatch, with all three complete application keys retained. -/
theorem rps14Segment_s {x y z xz yz r : Tree} {C : List (Tree × Tree)} {a b c : Nat}
    (h1 : rps14Segment x z xz C a) (h2 : rps14Segment y z yz C b)
    (h3 : rps14Segment xz yz r C c) :
    rps14Segment (.fork (.stem x) y) z r C (a+b+c+1) := by
  obtain ⟨L1,R1,ht1,hc1,hw1⟩ := h1
  obtain ⟨L2,R2,ht2,hc2,hw2⟩ := h2
  obtain ⟨L3,R3,ht3,hc3,hw3⟩ := h3
  refine ⟨_,R1++R2++R3++[(.fork (.stem x) y,z)],.s ht1 ht2 ht3,?_,?_⟩
  · intro q hq
    simp only [List.mem_append,List.mem_singleton] at hq ⊢
    rcases hq with ((hq | hq) | hq) | hq
    · have hh := hc1 q hq
      simp only [List.mem_append] at hh
      rcases hh with hh | hh <;> simp_all only [or_true,true_or]
    · have hh := hc2 q hq
      simp only [List.mem_append] at hh
      rcases hh with hh | hh <;> simp_all only [or_true,true_or]
    · have hh := hc3 q hq
      simp only [List.mem_append] at hh
      rcases hh with hh | hh <;> simp_all only [or_true,true_or]
    · simp_all only [or_true]
  · simp only [List.length_append,List.length_singleton]
    omega

theorem rps14Segment_tstem {w x y u r : Tree} {C : List (Tree × Tree)} {n : Nat}
    (h : rps14Segment x u r C n) :
    rps14Segment (.fork (.fork w x) y) (.stem u) r C (n+1) := by
  obtain ⟨L,R,ht,hc,hw⟩ := h
  refine ⟨_,R++[(.fork (.fork w x) y,.stem u)],.tstem ht,?_,?_⟩
  · intro q hq
    simp only [List.mem_append,List.mem_singleton] at hq ⊢
    rcases hq with hq | hq
    · have hh := hc q hq
      simp only [List.mem_append] at hh
      rcases hh with hh | hh <;> simp_all only [or_true,true_or]
    · simp_all only [or_true]
  · simp only [List.length_append,List.length_singleton]
    omega

theorem rps14Segment_tfork {w x y u v yu r : Tree} {C : List (Tree × Tree)} {a b : Nat}
    (h1 : rps14Segment y u yu C a) (h2 : rps14Segment yu v r C b) :
    rps14Segment (.fork (.fork w x) y) (.fork u v) r C (a+b+1) := by
  obtain ⟨L1,R1,ht1,hc1,hw1⟩ := h1
  obtain ⟨L2,R2,ht2,hc2,hw2⟩ := h2
  refine ⟨_,R1++R2++[(.fork (.fork w x) y,.fork u v)],.tfork ht1 ht2,?_,?_⟩
  · intro q hq
    simp only [List.mem_append,List.mem_singleton] at hq ⊢
    rcases hq with (hq | hq) | hq
    · have hh := hc1 q hq
      simp only [List.mem_append] at hh
      rcases hh with hh | hh <;> simp_all only [or_true,true_or]
    · have hh := hc2 q hq
      simp only [List.mem_append] at hh
      rcases hh with hh | hh <;> simp_all only [or_true,true_or]
    · simp_all only [or_true]
  · simp only [List.length_append,List.length_singleton]
    omega

/-- Expression execution whose primitive applications are actual segments. -/
inductive rps14EvSegment {V : Type} (ρ : V → Tree) (C : List (Tree × Tree)) : Expr V → Tree → Nat → Prop where
  | var (x) : rps14EvSegment ρ C (.var x) (ρ x) 0
  | const (t) : rps14EvSegment ρ C (.const t) t 0
  | app {p q a b r u v w} : rps14EvSegment ρ C p a u → rps14EvSegment ρ C q b v →
      rps14Segment a b r C w → rps14EvSegment ρ C (.app p q) r (u+v+w)

/-- Closed local expression work is priced by its actual cost, not its data size. -/
theorem rps14EvSegment_primitive {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree} {n : Nat}
    (h : Expr.EvC ρ e r n) (C : List (Tree × Tree)) : rps14EvSegment ρ C e r n := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ ht ih1 ih2 => exact .app ih1 ih2 (rps14Segment_primitive ht C)

/-- The complete bracket-abstraction trace, charged at its actual overhead. -/
theorem rps14Segment_lam {V : Type} {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree}
    {C : List (Tree × Tree)} {n : Nat} (h : rps14EvSegment (Expr.ext ρ v) C e r n) :
    rps14Segment (Expr.lam ρ e) v r C (n+Expr.overhead e) := by
  induction e generalizing r n with
  | var x =>
    cases x with
    | none =>
      cases h
      exact rps14Segment_primitive (EvalC.s (EvalC.stem _ _) (EvalC.leaf _) (EvalC.k _ _)) C
    | some x => cases h; exact rps14Segment_primitive (EvalC.k _ _) C
  | const t => cases h; exact rps14Segment_primitive (EvalC.k _ _) C
  | app p q ih1 ih2 =>
    cases h with
    | app h1 h2 h3 =>
      exact rps14Segment_mono (by simp only [Expr.overhead]; omega)
        (rps14Segment_s (ih1 h1) (ih2 h2) h3)

/-- Entering the literal `fxEntry` closure adds eighteen complete local keys. -/
theorem rps14Segment_entry {x a r : Tree} {body : FO} {C : List (Tree × Tree)} {n : Nat}
    (h : rps14Segment (comp body) (.fork x (.fork a .leaf)) r C n) :
    rps14Segment (Expr.lam (Expr.ext ρ0 x) (.app (.const (comp body)) bodyArg)) a r C (n+18) := by
  have hb := rps14Segment_lam (rps14EvSegment.app (rps14EvSegment.const _)
    (rps14EvSegment_primitive (gcBodyArg x a) C) h)
  exact rps14Segment_mono (by simp only [Expr.overhead,bodyArg]; omega) hb

/-- A compiled variable lookup touches only its bounded environment path. -/
theorem rps14Segment_var (P : List FO) {env : List Tree} {i : Nat} {t : Tree}
    (hi : env[i]? = some t) (C : List (Tree × Tree)) :
    rps14Segment (comp (.var i)) (.fork (fxCompile P) (encEnv env)) t C (14*i+17) :=
  rps14Segment_primitive (gcSim (gcRunC.var hi)) C

/-- Extending a complete child cover preserves the actual residual bound. -/
theorem rps14Segment_cover {a b r : Tree} {C D : List (Tree × Tree)} {n : Nat}
    (h : rps14Segment a b r C n) (hc : ∀ q ∈ C, q ∈ D) : rps14Segment a b r D n := by
  obtain ⟨L,R,ht,hcov,hw⟩ := h
  refine ⟨L,R,ht,?_,hw⟩
  intro q hq
  rcases List.mem_append.1 (hcov q hq) with hq | hq
  · exact List.mem_append_left _ (hc q hq)
  · exact List.mem_append_right _ hq

/-- Compiled stem construction has nine local application keys. -/
theorem rps14Segment_stem {x envT r : Tree} {e : FO} {C : List (Tree × Tree)} {n : Nat}
    (h : rps14Segment (comp e) (.fork x envT) r C n) :
    rps14Segment (comp (.stem e)) (.fork x envT) (.stem r) C (n+9) := by
  have hb := rps14Segment_lam (rps14EvSegment.app (rps14EvSegment.const .leaf)
    (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) h)
    (rps14Segment_primitive (EvalC.leaf r) C))
  exact rps14Segment_mono (by simp only [Expr.overhead]; omega) hb

/-- Constructor composition counts the compiler's actual seventeen wrappers. -/
theorem rps14Segment_fork {x envT u v : Tree} {a b : FO} {C : List (Tree × Tree)} {i j : Nat}
    (ha : rps14Segment (comp a) (.fork x envT) u C i)
    (hb : rps14Segment (comp b) (.fork x envT) v C j) :
    rps14Segment (comp (.fork a b)) (.fork x envT) (.fork u v) C (i+j+17) := by
  have h := rps14Segment_lam (rps14EvSegment.app
    (rps14EvSegment.app (rps14EvSegment.const _)
      (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) ha)
      (rps14Segment_primitive (EvalC.leaf _) C))
    (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) hb)
    (rps14Segment_primitive (EvalC.stem _ _) C))
  exact rps14Segment_mono (by simp only [Expr.overhead]; omega) h

/-- Every call includes dispatch, argument construction and the entry closure. -/
theorem rps14Segment_call {P : List FO} {f : Nat} {body e : FO} {env : List Tree}
    {a r : Tree} {C : List (Tree × Tree)} {u v : Nat}
    (hf : P[f]? = some body)
    (ha : rps14Segment (comp e) (.fork (fxCompile P) (encEnv env)) a C u)
    (hb : rps14Segment (comp body) (.fork (fxCompile P) (.fork a .leaf)) r C v) :
    rps14Segment (comp (.call f e)) (.fork (fxCompile P) (encEnv env)) r C (u+v+f+163) := by
  have h := rps14Segment_lam (rps14EvSegment.app
    (rps14EvSegment.app
      (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork (fxCompile P) (encEnv env))) none)
        (rps14Segment_primitive (gcFst _ _) C)) (rps14EvSegment.const _)
        (rps14Segment_primitive (gcTable P hf) C))
    (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork (fxCompile P) (encEnv env))) none) ha)
    (rps14Segment_entry hb))
  exact rps14Segment_mono (by simp only [Expr.overhead]; omega) h

/-- One-variable case closures: seventy local keys, then thirty-four. -/
theorem rps14Segment_branch1 {c x u envT r : Tree} {C : List (Tree × Tree)} {n : Nat}
    (h : rps14Segment c (.fork x (.fork u envT)) r C n) :
    ∃ m, rps14Segment (branch1 c) u m C 70 ∧
      rps14Segment m (.fork x envT) r C (n+34) := by
  obtain ⟨k,hk⟩ := rps14Segment_eval h
  have hfirst := rps14Segment_primitive (gcBranch1 hk).1 C
  have hlast := rps14Segment_lam (rps14EvSegment.app (rps14EvSegment.const c)
    (rps14EvSegment_primitive (gcBranch1Arg x u envT) C) h)
  exact ⟨_,hfirst,rps14Segment_mono (by simp only [Expr.overhead,branch1Arg]; omega) hlast⟩

/-- Two-variable case closures include all intermediate closure keys. -/
theorem rps14Segment_branch2 {c x u v envT r : Tree} {C : List (Tree × Tree)} {n : Nat}
    (h : rps14Segment c (.fork x (.fork v (.fork u envT))) r C n) :
    ∃ m1 m2 k1 k2, rps14Segment (branch2 c) u m1 C k1 ∧
      rps14Segment m1 v m2 C k2 ∧ k1+k2=359 ∧
      rps14Segment m2 (.fork x envT) r C (n+40) := by
  rw [branch2_eq]
  refine ⟨_,_,_,_,
    rps14Segment_primitive (Expr.lam_cost (gcAbs_cost (Expr.ext ρ0 u)
      (Expr.abs (.app (.const c) branch2Arg)))) C,
    rps14Segment_primitive (Expr.lam_cost (gcAbs_cost (Expr.ext (Expr.ext ρ0 u) v)
      (.app (.const c) branch2Arg))) C,?_,?_⟩
  · simp only [gcAbsCost,Expr.overhead,Expr.abs,branch2Arg]
  · have hb := rps14Segment_lam (rps14EvSegment.app (rps14EvSegment.const c)
      (rps14EvSegment_primitive (gcBranch2Arg x u v envT) C) h)
    exact rps14Segment_mono (by simp only [Expr.overhead,branch2Arg]; omega) hb

/-- Leaf case, including triage and the selected body. -/
theorem rps14Segment_caseLeaf {x envT r : Tree} {e e0 e1 e2 : FO}
    {C : List (Tree × Tree)} {a b : Nat}
    (hs : rps14Segment (comp e) (.fork x envT) .leaf C a)
    (hb : rps14Segment (comp e0) (.fork x envT) r C b) :
    rps14Segment (comp (.case e e0 e1 e2)) (.fork x envT) r C (a+b+26) := by
  have h := rps14Segment_lam (rps14EvSegment.app
    (rps14EvSegment.app (rps14EvSegment_primitive (gcTri (Expr.ext ρ0 (.fork x envT)) (comp e0) (branch1 (comp e1)) (branch2 (comp e2))) C)
      (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) hs)
      (rps14Segment_primitive (EvalC.tleaf (comp e0) (branch1 (comp e1)) (branch2 (comp e2))) C)) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) hb)
  exact rps14Segment_mono (by simp only [Expr.overhead,Expr.tri]; omega) h

/-- Unary case, including branch closure creation and environment packaging. -/
theorem rps14Segment_caseStem {x envT u r : Tree} {e e0 e1 e2 : FO}
    {C : List (Tree × Tree)} {a b : Nat}
    (hs : rps14Segment (comp e) (.fork x envT) (.stem u) C a)
    (hb : rps14Segment (comp e1) (.fork x (.fork u envT)) r C b) :
    rps14Segment (comp (.case e e0 e1 e2)) (.fork x envT) r C (a+b+130) := by
  obtain ⟨m,h1,h2⟩ := rps14Segment_branch1 hb
  have h := rps14Segment_lam (rps14EvSegment.app
    (rps14EvSegment.app (rps14EvSegment_primitive (gcTri (Expr.ext ρ0 (.fork x envT)) (comp e0) (branch1 (comp e1)) (branch2 (comp e2))) C)
      (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) hs)
      (rps14Segment_tstem (w := comp e0) (y := branch2 (comp e2)) h1)) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) h2)
  exact rps14Segment_mono (by simp only [Expr.overhead,Expr.tri]; omega) h

/-- Binary case, including both bound variables and both closure applications. -/
theorem rps14Segment_caseFork {x envT u v r : Tree} {e e0 e1 e2 : FO}
    {C : List (Tree × Tree)} {a b : Nat}
    (hs : rps14Segment (comp e) (.fork x envT) (.fork u v) C a)
    (hb : rps14Segment (comp e2) (.fork x (.fork v (.fork u envT))) r C b) :
    rps14Segment (comp (.case e e0 e1 e2)) (.fork x envT) r C (a+b+425) := by
  obtain ⟨m1,m2,k1,k2,h1,h2,hk,h3⟩ := rps14Segment_branch2 hb
  have h := rps14Segment_lam (rps14EvSegment.app
    (rps14EvSegment.app (rps14EvSegment_primitive (gcTri (Expr.ext ρ0 (.fork x envT)) (comp e0) (branch1 (comp e1)) (branch2 (comp e2))) C)
      (rps14EvSegment.app (rps14EvSegment.const _) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) hs)
      (rps14Segment_tfork (w := comp e0) (x := branch1 (comp e1)) h1 h2)) (rps14EvSegment.var (ρ := Expr.ext ρ0 (.fork x envT)) none) h3)
  exact rps14Segment_mono (by simp only [Expr.overhead,Expr.tri]; omega) h

end Tree
end TreeCalculus

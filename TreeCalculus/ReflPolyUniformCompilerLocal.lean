/-
# Literal compiler dispatch and branch-copy bounds

**`rpu14Bounded_table`** follows the actual finite self-code wrapper and
function-table lookup, including every argument copied by its fixed point.
**`rpu14Bounded_entry`** and **`rpu14Bounded_branch1`** preserve the bounded
child trace through the compiler's actual entry and branch closures.
The hypotheses refer to literal tree sizes, not extensional substitutes.

Not proved here. Source peak analysis and descriptor checks still must
supply these literal bounds uniformly. No cost bound alone is used to
assert that the intermediate values fit them.
-/
import TreeCalculus.ReflPolyUniformCompilerBound

namespace TreeCalculus
namespace Tree
open Expr

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem rpu14Bounded_sel (B : Nat) : ∀ (P : List FO) (f : Nat) (body : FO),
    P[f]?=some body → Rpu14Bounded B (sel P) (num f) (bodyT body) (f+1)
  | [],f,body,h => by cases h
  | b::bs,0,body,h => by cases h;exact .tleaf _ _ _
  | b::bs,f+1,body,h => .tstem (rpu14Bounded_sel B bs f body h)

theorem rpu14Bounded_bodyArg (B : Nat) (x a : Tree) :
    Rpu14EvBounded B (ext (ext ρ0 x) a) bodyArg (fork x (fork a leaf)) 4 :=
  rpu14EvBounded_cast (.app (.app (.const _) (.var (some none)) (.leaf x))
    (.app (.app (.const _) (.var none) (.leaf a)) (.const leaf) (.stem a leaf))
    (.stem x _)) (by omega)

theorem rpu14Bounded_branch1Arg (B : Nat) (s u envT : Tree) (hb : 2*envT.size≤B) :
    Rpu14EvBounded B (ext (ext ρ0 u) (fork s envT)) branch1Arg (fork s (fork u envT)) 13 :=
  rpu14EvBounded_cast (.app
    (.app (.const _) (.app (.const _) (.var none) (rpu14Bounded_fst B s envT)) (.leaf s))
    (.app (.app (.const _) (.var (some none)) (.leaf u))
      (.app (.const _) (.var none) (rpu14Bounded_snd B s envT hb)) (.stem u envT))
    (.stem s _)) (by omega)

theorem rpu14Bounded_branch2Arg (B : Nat) (s u v envT : Tree) (hb : 2*envT.size≤B) :
    Rpu14EvBounded B (ext (ext (ext ρ0 u) v) (fork s envT)) branch2Arg
      (fork s (fork v (fork u envT))) 15 :=
  rpu14EvBounded_cast (.app
    (.app (.const _) (.app (.const _) (.var none) (rpu14Bounded_fst B s envT)) (.leaf s))
    (.app (.app (.const _) (.var (some none)) (.leaf v))
      (.app (.app (.const _) (.var (some (some none))) (.leaf u))
        (.app (.const _) (.var none) (rpu14Bounded_snd B s envT hb)) (.stem u envT)) (.stem v _))
    (.stem s _)) (by omega)

theorem rpu14Bounded_entry {B : Nat} {x a r : Tree} {body : FO} {m : Nat}
    (h : Rpu14Bounded B (comp body) (fork x (fork a leaf)) r m) (hb : 2*a.size≤B) :
    Rpu14Bounded B (lam (ext ρ0 x) (.app (.const (comp body)) bodyArg)) a r (m+18) :=
  rpu14Bounded_cast (rpu14Bounded_lam
    (.app (.const _) (rpu14Bounded_bodyArg B x a) h) hb)
    (by simp only [overhead,bodyArg];omega)

theorem rpu14Bounded_branch1 {B : Nat} {c s u envT r : Tree} {n : Nat}
    (h : Rpu14Bounded B c (fork s (fork u envT)) r n)
    (hu : 2*u.size≤B) (hs : 2*(fork s envT).size≤B) :
    Rpu14Bounded B (branch1 c) u (lam (ext ρ0 u) (.app (.const c) branch1Arg)) 70 ∧
      Rpu14Bounded B (lam (ext ρ0 u) (.app (.const c) branch1Arg)) (fork s envT) r (n+34) := by
  constructor
  · rw [branch1_eq]
    exact rpu14Bounded_cast (rpu14Bounded_lam (rpu14Bounded_abs (ext ρ0 u) B _) hu)
      (by simp only [gcAbsCost,overhead,Expr.abs,branch1Arg])
  · have he : 2*envT.size≤B := by simp only [size] at hs;omega
    exact rpu14Bounded_cast (rpu14Bounded_lam
      (.app (.const c) (rpu14Bounded_branch1Arg B s u envT he) h) hs)
      (by simp only [overhead,branch1Arg];omega)

theorem rpu14Bounded_branch2 {B : Nat} {c s u v envT r : Tree} {n : Nat}
    (h : Rpu14Bounded B c (fork s (fork v (fork u envT))) r n)
    (hu : 2*u.size≤B) (hv : 2*v.size≤B) (hs : 2*(fork s envT).size≤B) :
    ∃ m1 m2 k1 k2, Rpu14Bounded B (branch2 c) u m1 k1 ∧
      Rpu14Bounded B m1 v m2 k2 ∧ k1+k2=359 ∧
      Rpu14Bounded B m2 (fork s envT) r (n+40) := by
  have he : 2*envT.size≤B := by simp only [size] at hs;omega
  rw [branch2_eq]
  refine ⟨_,_,_,_,rpu14Bounded_lam (rpu14Bounded_abs (ext ρ0 u) B _) hu,
    rpu14Bounded_lam (rpu14Bounded_abs (ext (ext ρ0 u) v) B _) hv,?_,?_⟩
  · simp only [gcAbsCost,overhead,Expr.abs,branch2Arg]
  · exact rpu14Bounded_cast (rpu14Bounded_lam
      (.app (.const c) (rpu14Bounded_branch2Arg B s u v envT he) h) hs)
      (by simp only [overhead,branch2Arg];omega)

def rpu14CompilerOmega (P : List FO) : Tree := fxOmega (lam ρ0 (abs (fxFE P)))

theorem rpu14Bounded_table (P : List FO) {B f : Nat} {body : FO} (hf : P[f]?=some body)
    (hn : 2*(num f).size≤B) (hc : 2*(fxCompile P).size≤B)
    (hw : 2*(rpu14CompilerOmega P).size≤B) :
    Rpu14Bounded B (fxCompile P) (num f)
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) (f+127) := by
  have hbody : Rpu14Bounded B (bodyT body) (fxCompile P)
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) 52 := by
    rw [bodyT_eq]
    exact rpu14Bounded_cast (rpu14Bounded_lam (rpu14Bounded_abs (ext ρ0 (fxCompile P)) B _) hc)
      (by simp only [gcAbsCost,overhead,Expr.abs,bodyArg])
  have hfx : Rpu14Bounded B (lam (ext ρ0 (fxCompile P)) (fxFE P)) (num f)
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) (f+61) := by
    have hb : Rpu14EvBounded B (ext (ext ρ0 (fxCompile P)) (num f)) (fxFE P)
        (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg))
        (0+0+(f+1)+0+52) :=
      .app (.app (.const _) (.var none) (rpu14Bounded_sel B P f body hf)) (.var (some none)) hbody
    exact rpu14Bounded_cast (rpu14Bounded_lam hb hn) (by simp only [overhead,fxFE];omega)
  have hF : Rpu14Bounded B (lam ρ0 (abs (fxFE P))) (fxCompile P)
      (lam (ext ρ0 (fxCompile P)) (fxFE P)) 25 :=
    rpu14Bounded_cast (rpu14Bounded_lam (rpu14Bounded_abs (ext ρ0 (fxCompile P)) B _) hc)
      (by simp only [gcAbsCost,overhead,Expr.abs,fxFE])
  have hω : Rpu14Bounded B (rpu14CompilerOmega P) (rpu14CompilerOmega P)
      (lam (ext ρ0 (fxCompile P)) (fxFE P)) 58 :=
    rpu14Bounded_cast (rpu14Bounded_lam
      (.app (.const _) (rpu14Bounded_abs (ext ρ0 (rpu14CompilerOmega P)) B fxInner) hF) hw)
      (by simp only [gcAbsCost,overhead,Expr.abs,fxInner])
  have hb : Rpu14EvBounded B (ext (ext ρ0 (rpu14CompilerOmega P)) (num f)) fxInner
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg))
      (0+0+58+0+(f+61)) :=
    .app (.app (.var (some none)) (.var (some none)) hω) (.var none) hfx
  exact rpu14Bounded_cast (rpu14Bounded_lam hb hn) (by simp only [overhead,fxInner];omega)

end Tree
end TreeCalculus

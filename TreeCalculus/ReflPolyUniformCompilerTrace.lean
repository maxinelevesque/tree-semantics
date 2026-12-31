/-
# Whole literal-compiler traces from source intermediate bounds

**`rpu14Compiled_copy_bound`** derives a strict all-rule copy bound from
actual environments and intermediate values of the weighted source run.
It includes table lookup, the finite self-code wrapper and branch closure
construction. The certificate is the existing source derivation, not a
replacement evaluator or a claimed bound from final output alone.

Not proved here. The source-coverage bound is an explicit obligation here;
a descriptor must derive it from checked syntax and serialize/check the
corresponding resource analysis before this is an own-tier interpreter.
-/
import TreeCalculus.ReflPolyUniformCompilerLocal

namespace TreeCalculus
namespace Tree
open Expr

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive Rpu14BoundedRun (P : List FO) (Q : Nat) : List Tree → FO → Tree → Nat → Nat → Prop where
  | var {env i t} : env[i]?=some t → (encEnv env).size≤Q → t.size≤Q →
      Rpu14BoundedRun P Q env (.var i) t 1 (14*i+17)
  | leaf {env} : (encEnv env).size≤Q → leaf.size≤Q → Rpu14BoundedRun P Q env .leaf leaf 1 1
  | stem {env e t k w} : (encEnv env).size≤Q → (stem t).size≤Q →
      Rpu14BoundedRun P Q env e t k w → Rpu14BoundedRun P Q env (.stem e) (stem t) (k+1) (w+9)
  | fork {env a b u v k1 k2 w1 w2} : (encEnv env).size≤Q → (fork u v).size≤Q →
      Rpu14BoundedRun P Q env a u k1 w1 → Rpu14BoundedRun P Q env b v k2 w2 →
      Rpu14BoundedRun P Q env (.fork a b) (fork u v) (k1+k2+1) (w1+w2+17)
  | caseLeaf {env e a b c r k1 k2 w1 w2} : (encEnv env).size≤Q → r.size≤Q →
      Rpu14BoundedRun P Q env e leaf k1 w1 → Rpu14BoundedRun P Q env a r k2 w2 →
      Rpu14BoundedRun P Q env (.case e a b c) r (k1+k2+1) (w1+w2+26)
  | caseStem {env e a b c u r k1 k2 w1 w2} : (encEnv env).size≤Q → r.size≤Q →
      Rpu14BoundedRun P Q env e (stem u) k1 w1 → Rpu14BoundedRun P Q (u::env) b r k2 w2 →
      Rpu14BoundedRun P Q env (.case e a b c) r (k1+k2+1) (w1+w2+130)
  | caseFork {env e a b c u v r k1 k2 w1 w2} : (encEnv env).size≤Q → r.size≤Q →
      Rpu14BoundedRun P Q env e (fork u v) k1 w1 → Rpu14BoundedRun P Q (v::u::env) c r k2 w2 →
      Rpu14BoundedRun P Q env (.case e a b c) r (k1+k2+1) (w1+w2+425)
  | call {env f e a body r k1 k2 w1 w2} : (encEnv env).size≤Q → r.size≤Q →
      Rpu14BoundedRun P Q env e a k1 w1 → P[f]?=some body →
      Rpu14BoundedRun P Q [a] body r k2 w2 →
      Rpu14BoundedRun P Q env (.call f e) r (k1+k2+1) (w1+w2+f+163)

def rpu14SourceCovered {P env e r k w} (_h : gcRunC P env e r k w) (Q : Nat) : Prop :=
  Rpu14BoundedRun P Q env e r k w

theorem rpu14BoundedRun_env {P Q env e r k w} (h : Rpu14BoundedRun P Q env e r k w) :
    (encEnv env).size≤Q := by cases h <;> assumption

theorem rpu14BoundedRun_result {P Q env e r k w} (h : Rpu14BoundedRun P Q env e r k w) :
    r.size≤Q := by cases h <;> assumption

theorem rpu14BoundedRun_erase {P Q env e r k w} (h : Rpu14BoundedRun P Q env e r k w) :
    gcRunC P env e r k w := by
  induction h with
  | var hv _ _ => exact .var hv
  | leaf _ _ => exact .leaf
  | stem _ _ _ ih => exact .stem ih
  | fork _ _ _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ _ _ ih1 ih2 => exact .caseLeaf ih1 ih2
  | caseStem _ _ _ _ ih1 ih2 => exact .caseStem ih1 ih2
  | caseFork _ _ _ _ ih1 ih2 => exact .caseFork ih1 ih2
  | call _ _ _ hf _ ih1 ih2 => exact .call ih1 hf ih2

theorem rpu14BoundedRun_mono {P Q R env e r k w} (h : Rpu14BoundedRun P Q env e r k w)
    (hQR : Q≤R) : Rpu14BoundedRun P R env e r k w := by
  induction h with
  | var hv he hr => exact .var hv (Nat.le_trans he hQR) (Nat.le_trans hr hQR)
  | leaf he hr => exact .leaf (Nat.le_trans he hQR) (Nat.le_trans hr hQR)
  | stem he hr _ ih => exact .stem (Nat.le_trans he hQR) (Nat.le_trans hr hQR) ih
  | fork he hr _ _ ih1 ih2 => exact .fork (Nat.le_trans he hQR) (Nat.le_trans hr hQR) ih1 ih2
  | caseLeaf he hr _ _ ih1 ih2 => exact .caseLeaf (Nat.le_trans he hQR) (Nat.le_trans hr hQR) ih1 ih2
  | caseStem he hr _ _ ih1 ih2 => exact .caseStem (Nat.le_trans he hQR) (Nat.le_trans hr hQR) ih1 ih2
  | caseFork he hr _ _ ih1 ih2 => exact .caseFork (Nat.le_trans he hQR) (Nat.le_trans hr hQR) ih1 ih2
  | call he hr _ hf _ ih1 ih2 => exact .call (Nat.le_trans he hQR) (Nat.le_trans hr hQR) ih1 hf ih2

theorem rpu14SourceCovered_mono {P env e r k w} {h : gcRunC P env e r k w} {Q R}
    (hc : rpu14SourceCovered h Q) (hQR : Q≤R) : rpu14SourceCovered h R :=
  rpu14BoundedRun_mono hc hQR

theorem rpu14Bounded_tri {V : Type} (ρ : V → Tree) (B : Nat) (w x y : Tree) :
    Rpu14EvBounded B ρ (tri (.const w) (.const x) (.const y)) (fork (fork w x) y) 4 :=
  rpu14EvBounded_cast (.app (.app (.const _)
    (.app (.app (.const _) (.const w) (.leaf w)) (.const x) (.stem w x)) (.leaf _))
    (.const y) (.stem _ y)) (by omega)

/-- Every S guard refers to a literal argument appearing in the compiler. -/
theorem rpu14Compiled_copy_bound {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k w : Nat}
    (h : gcRunC P env e r k w) : ∀ Q B,
    rpu14SourceCovered h Q → 2*((fxCompile P).size+Q+1)≤B →
    2*(rpu14CompilerOmega P).size≤B →
    (∀ f body, P[f]?=some body → 2*(num f).size≤B) →
    Rpu14Bounded B (comp e) (fork (fxCompile P) (encEnv env)) r w := by
  intro Q B hp hs hw hn
  change Rpu14BoundedRun P Q env e r k w at hp
  clear h
  induction hp with
  | @var env i t hv he hr =>
    have hen : 2*(encEnv env).size≤B := by omega
    have hstate : 2*(fork (fxCompile P) (encEnv env)).size≤B := by simp only [size];omega
    have hb : Rpu14EvBounded B (ext ρ0 (fork (fxCompile P) (encEnv env)))
        (.app (.const (nthT i)) (.app (.const sndT) (.var none))) t
        (0+(0+0+6)+(14*i+3)) :=
      .app (.const _) (.app (.const _) (.var none)
        (rpu14Bounded_snd B (fxCompile P) (encEnv env) hen)) (rpu14Bounded_nth B i env t hv hen)
    exact rpu14Bounded_cast (rpu14Bounded_lam hb hstate) (by simp only [overhead];omega)
  | leaf _ _ => exact .k _ _
  | @stem env e t k w he hr hp ih =>
    have hstate : 2*(fork (fxCompile P) (encEnv env)).size≤B := by simp only [size];omega
    exact rpu14Bounded_cast (rpu14Bounded_lam
      (.app (.const _) (.app (.const _) (.var none) ih) (.leaf _)) hstate)
      (by simp only [overhead];omega)
  | @fork env a b u v k1 k2 w1 w2 he hr ha hb ih1 ih2 =>
    have hstate : 2*(fork (fxCompile P) (encEnv env)).size≤B := by simp only [size];omega
    exact rpu14Bounded_cast (rpu14Bounded_lam (.app
      (.app (.const _) (.app (.const _) (.var none) ih1) (.leaf _))
      (.app (.const _) (.var none) ih2) (.stem _ _)) hstate)
      (by simp only [overhead];omega)
  | @caseLeaf env e e0 e1 e2 r k1 k2 w1 w2 he hr hp hb ih1 ih2 =>
    have hstate : 2*(fork (fxCompile P) (encEnv env)).size≤B := by simp only [size];omega
    exact rpu14Bounded_cast (rpu14Bounded_lam (.app
      (.app (rpu14Bounded_tri _ B _ _ _)
        (.app (.const _) (.var none) ih1) (.tleaf _ _ _)) (.var none) ih2) hstate)
      (by simp only [overhead,tri];omega)
  | @caseStem env e e0 e1 e2 u r k1 k2 w1 w2 he hr hp hb ih1 ih2 =>
    have hstate : 2*(fork (fxCompile P) (encEnv env)).size≤B := by simp only [size];omega
    have hu : 2*u.size≤B := by have hh:=rpu14BoundedRun_result hp;simp only [size] at hh;omega
    obtain ⟨b1,b2⟩ := rpu14Bounded_branch1 ih2 hu hstate
    exact rpu14Bounded_cast (rpu14Bounded_lam (.app
      (.app (rpu14Bounded_tri _ B _ _ _)
        (.app (.const _) (.var none) ih1) (.tstem b1)) (.var none) b2) hstate)
      (by simp only [overhead,tri];omega)
  | @caseFork env e e0 e1 e2 u v r k1 k2 w1 w2 he hr hp hb ih1 ih2 =>
    have hstate : 2*(fork (fxCompile P) (encEnv env)).size≤B := by simp only [size];omega
    have hu : 2*u.size≤B := by have hh:=rpu14BoundedRun_result hp;simp only [size] at hh;omega
    have hv : 2*v.size≤B := by have hh:=rpu14BoundedRun_result hp;simp only [size] at hh;omega
    obtain ⟨m1,m2,j1,j2,hb1,hb2,hk,hb3⟩ := rpu14Bounded_branch2 ih2 hu hv hstate
    exact rpu14Bounded_cast (rpu14Bounded_lam (.app
      (.app (rpu14Bounded_tri _ B _ _ _)
        (.app (.const _) (.var none) ih1) (.tfork hb1 hb2)) (.var none) hb3) hstate)
      (by simp only [overhead,tri];omega)
  | @call env f e a body r k1 k2 w1 w2 he hr hp hf hb ih1 ih2 =>
    have hstate : 2*(fork (fxCompile P) (encEnv env)).size≤B := by simp only [size];omega
    have hc : 2*(fxCompile P).size≤B := by omega
    have ha : 2*a.size≤B := by have hh:=rpu14BoundedRun_result hp;omega
    exact rpu14Bounded_cast (rpu14Bounded_lam (.app
      (.app (.app (.const _) (.var none) (rpu14Bounded_fst B _ _)) (.const _)
        (rpu14Bounded_table P hf (hn f body hf) hc hw))
      (.app (.const _) (.var none) ih1) (rpu14Bounded_entry ih2 ha)) hstate)
      (by simp only [overhead];omega)

end Tree
end TreeCalculus

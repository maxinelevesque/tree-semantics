/-
# Copy bounds for the literal bracket compiler

**`rpu14Bounded_lam`** proves that bracket abstraction adds only copies of
its actual argument, and preserves every bounded body application.
**`rpu14Bounded_abs`** handles actual closure construction without adding
an S-copy premise. **`rpu14Bounded_fst`**, **`rpu14Bounded_snd`** and
**`rpu14Bounded_nth`** charge the actual environment being inspected.

Not proved here. These are compositional literal-compiler lemmas. Their
normal resource bounds must still be derived from checked source syntax;
no final-output bound is being substituted for an intermediate bound.
-/
import TreeCalculus.ReflPolyUniformMachine

namespace TreeCalculus
namespace Tree
open Expr

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem rpu14Bounded_cast {B a b r n m} (h : Rpu14Bounded B a b r n) (he : n=m) :
    Rpu14Bounded B a b r m := he ▸ h

inductive Rpu14EvBounded (B : Nat) {V : Type} (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : Rpu14EvBounded B ρ (.var x) (ρ x) 0
  | const (t) : Rpu14EvBounded B ρ (.const t) t 0
  | app {p q a b r n1 n2 n3} : Rpu14EvBounded B ρ p a n1 →
      Rpu14EvBounded B ρ q b n2 → Rpu14Bounded B a b r n3 →
      Rpu14EvBounded B ρ (.app p q) r (n1+n2+n3)

theorem rpu14EvBounded_cast {B V} {ρ : V → Tree} {e r n m}
    (h : Rpu14EvBounded B ρ e r n) (he : n=m) : Rpu14EvBounded B ρ e r m := he ▸ h

theorem rpu14EvBounded_evC {B V} {ρ : V → Tree} {e r n}
    (h : Rpu14EvBounded B ρ e r n) : Expr.EvC ρ e r n := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h ih1 ih2 => exact .app ih1 ih2 (rpu14Bounded_evalC h)

theorem rpu14Bounded_lam {V : Type} {ρ : V → Tree} {B : Nat} :
    ∀ {e : Expr (Option V)} {v r n}, Rpu14EvBounded B (ext ρ v) e r n →
      2*v.size≤B → Rpu14Bounded B (lam ρ e) v r (n+overhead e) := by
  intro e
  induction e with
  | var x =>
    intro v r n h hb
    cases x with
    | none =>
      cases h
      exact rpu14Bounded_cast (.s hb (.stem _ _) (.leaf _) (.k _ _)) (by simp [overhead])
    | some x =>
      cases h
      exact rpu14Bounded_cast (.k _ _) (by simp [overhead])
  | const t =>
    intro v r n h hb
    cases h
    exact rpu14Bounded_cast (.k _ _) (by simp [overhead])
  | app p q ihp ihq =>
    intro v r n h hb
    cases h with
    | app hp hq hcall =>
      exact rpu14Bounded_cast (.s hb (ihp hp hb) (ihq hq hb) hcall)
        (by simp only [overhead];omega)

theorem rpu14Bounded_abs {V : Type} (ρ : V → Tree) (B : Nat) :
    ∀ e : Expr (Option V), Rpu14EvBounded B ρ (abs e) (lam ρ e) (gcAbsCost e)
  | .var none => .const _
  | .var (some x) => rpu14EvBounded_cast (.app (.const _) (.var x) (.stem _ _)) (by simp [gcAbsCost])
  | .const t => .const _
  | .app p q => rpu14EvBounded_cast
      (.app (.app (.const _) (.app (.const _) (rpu14Bounded_abs ρ B p) (.leaf _)) (.leaf _))
        (rpu14Bounded_abs ρ B q) (.stem _ _)) (by simp only [gcAbsCost];omega)

theorem rpu14Bounded_fst (B : Nat) (a b : Tree) : Rpu14Bounded B fstT (fork a b) a 3 :=
  .tfork (.stem _ _) (.k _ _)

theorem rpu14Bounded_snd (B : Nat) (a b : Tree) (hb : 2*b.size≤B) :
    Rpu14Bounded B sndT (fork a b) b 6 :=
  .tfork (.k _ _) (.s hb (.stem _ _) (.leaf _) (.k _ _))

theorem rpu14Bounded_nth (B : Nat) : ∀ (i : Nat) (env : List Tree) (t : Tree),
    env[i]?=some t → 2*(encEnv env).size≤B →
      Rpu14Bounded B (nthT i) (encEnv env) t (14*i+3)
  | 0,[],t,h,_ => by cases h
  | 0,v::vs,t,h,hb => by cases h;exact rpu14Bounded_fst B v (encEnv vs)
  | i+1,[],t,h,_ => by cases h
  | i+1,v::vs,t,h,hb => by
    have ht : 2*(encEnv vs).size≤B := by simp only [encEnv,size] at hb;omega
    have hh : Rpu14EvBounded B (ext ρ0 (encEnv (v::vs)))
        (.app (.const (nthT i)) (.app (.const sndT) (.var none))) t
        (0+(0+0+6)+(14*i+3)) :=
      .app (.const _) (.app (.const _) (.var none) (rpu14Bounded_snd B v (encEnv vs) ht))
        (rpu14Bounded_nth B i vs t h ht)
    exact rpu14Bounded_cast (rpu14Bounded_lam hh hb) (by simp only [overhead];omega)

end Tree
end TreeCalculus

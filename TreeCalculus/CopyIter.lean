import TreeCalculus.EssentialBound
import TreeCalculus.CopyTyped
import TreeCalculus.Lowering

/-!
# A typing discipline with iteration, through the volume of copies

`Tree.CopyTyped` bounds the copies of a typed program by a constant, so its
programs run in linear time, but it has no iteration: an iteration copies its
step's code once per level, and `2^copies` is then exponential in the input.
Counting essential copies (`Tree.EvalE`, or the uniform count `Tree.EvalU` of
`Tree.EssentialBound`) should not change this, since the step's code is used
by both branches of the S step that copies it; this is argued, not proved
(`level_eval` proves only that one counted copy per level suffices).

What changes it is to weigh each copy by the size of what it copies. By
`Tree.EvalU.cost_le_volume`, work plus three times the result's size is at
most `3 (|a| + |b|) + 1` plus three times the volume copied, with no
exponential. A copy of the iterator's code has a fixed size, the step's size
plus `955` (`size_iterW`), and the routing copies of the data that every
compiled closure makes are uniform (`Tree.EvalU.sl`, `Tree.EvalU.sr`), so free.
So iterating a step `S` that copies nothing takes work at most
`3 (|iterT S| + |d|) + 2 + 3 (|S| + 956) · |m|` on the count `m` and the datum
`d` (`iter_copyFree_linear`).

The discipline is CopyTyped's language (`Tree.CopyTyped.Tm`) compiled with the
affine bracket abstraction `Expr.absA`/`Expr.lamA`, with potentials in the
manner of amortized resource analysis. The type `data k` is a tree carrying
`k` units of potential per node. The potential pays for the volume copied:
a variable of type `data k` may be used several times in a body if the
argument carries enough potential to pay for the copies of it and for each
use; function-typed variables are used at most once. Iteration is a constant:
for a closed step `λ.b` of type `data j ⊸ data j`, the tree `iterT S`
(`S` the compiled step) has type `data k ⊸ data j ⊸ data j` when `k` pays for
one run of the step and one copy of the iterator's code per level. It applies
the step once per leading stem of its first argument (the numeral `num n` has
`n`). The step may inspect code: constants include every tree that runs
without copying (`CopyFree`), such as the triage programs of
`Tree.CopyTyped.Inert`, and the term former `tri` is triage.

* `Expr.EvU`, `Expr.lamA_evalU`   **a closure compiled by `lamA` copies its argument only at
                                  application nodes that use it on both sides**, each copy of
                                  volume the argument's size; every other S step is uniform
* `Ty`, `Real`, `Sub`             types `data k` and `A ⊸ B`, realizability with a potential
                                  that pays for the volume copied
* `iterT`, `iter_run`, `iter_fun`, `iter_real`   **the iterator: one copy of its own code per
                                  level, and a realizer of `data k ⊸ data j ⊸ data j`**
* `size_iterW`, `iter_copyFree_linear`   **iterating a copy-free step takes linear time**
* `Typed`, `Typed.sound`          **the fundamental lemma**: a typed term evaluates, and its
                                  volume plus the potential of its value is at most its budget
                                  plus the potential it draws from the context
* `closed_volume`, `closed_linear`   **a typed closed program of type `data k ⊸ B` runs on
                                  every input `x` with volume at most `c + k |x|`, and so in work
                                  at most `3 (|P| + |x|) + 1 + 3 (c + k |x|)`: linear time**
* `closed_size`, `mult_not_typed`   its result is linear in its input, so no typed program
                                  multiplies numerals
* `addProg_typed`, `addProg_spec`, `addProg_linear`   addition of numerals by iterating `△`,
                                  typed, run, and its linear bound
* `rightProg_typed`, `rightProg_spec`   a program that walks `n` steps down the right spine of a
                                  tree, run on the code of `Tree.isForkT` and on its own code
* `dblStep_typed`, `dbl_iter_size`, `dbl_not_iterable`   **the step `λd. △ d d` is typed at
                                  `data (2j+1) ⊸ data j` but at no type `data j ⊸ data j`**:
                                  iterating it doubles the size at each level, which the
                                  fundamental lemma excludes

So the resource bounded is work, and the bound is linear in the size of the
input, with constants read off the typing derivation and the size of the
program: typed programs run in linear time, in particular in polynomial time.

Not proved, and not claimed. The discipline captures linear time and no more:
a step must be closed and its type must not ask for more potential than it
returns, so iterations cannot be nested to multiply; results are linear in the
input (`closed_size`), so multiplication of numerals is not typable
(`mult_not_typed`), and polynomial time is not captured. I do not claim that
every linear-time function is typable. Polynomial potentials, which would
type multiplication, are not attempted. `CopyFree` is a semantic condition and
typing is a relation, not a checker. The model is strict evaluation, not
disp's evaluator. The amortized method and its use for linear bounds are
standard; what is new here is only its transport to tree calculus with triage,
with copies weighted by volume and routing copies free.
-/

namespace TreeCalculus
namespace Tree

/-! ## Expressions, with work, copies and volume -/

namespace Expr
variable {V : Type}

/-- Evaluation of an expression with work, copies and volume. -/
inductive EvU (ρ : V → Tree) : Expr V → Tree → Nat → Nat → Nat → Prop where
  | var (x) : EvU ρ (var x) (ρ x) 0 0 0
  | const (t) : EvU ρ (const t) t 0 0 0
  | app {e1 e2 a b r n1 n2 n3 c1 c2 c3 v1 v2 v3} :
      EvU ρ e1 a n1 c1 v1 → EvU ρ e2 b n2 c2 v2 → EvalU a b r n3 c3 v3 →
      EvU ρ (app e1 e2) r (n1 + n2 + n3) (c1 + c2 + c3) (v1 + v2 + v3)

theorem EvU.cast {ρ : V → Tree} {e : Expr V} {r : Tree} {n c w n' c' w' : Nat}
    (h : EvU ρ e r n c w) (e1 : n = n') (e2 : c = c') (e3 : w = w') : EvU ρ e r n' c' w' := by
  subst e1 e2 e3; exact h

theorem EvU.ev {ρ : V → Tree} {e : Expr V} {r : Tree} {n c w : Nat} (h : EvU ρ e r n c w) :
    Ev ρ e r := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h3 ih1 ih2 => exact .app ih1 ih2 h3.eval

/-- A body that does not use the variable evaluates the same way whatever the
variable holds. -/
theorem EvU.indep {ρ : V → Tree} {z z' : Tree} :
    ∀ {e : Expr (Option V)} {r : Tree} {n c w : Nat},
    occ e = 0 → EvU (ext ρ z) e r n c w → EvU (ext ρ z') e r n c w
  | Expr.var none, _, _, _, _, h, _ => by simp [occ] at h
  | Expr.var (some x), _, _, _, _, _, hev => by cases hev; exact .var (some x)
  | Expr.const _, _, _, _, _, _, hev => by cases hev; exact .const _
  | Expr.app p q, _, _, _, _, h, hev => by
    simp only [occ] at h
    cases hev with
    | app h1 h2 h3 => exact .app (EvU.indep (by omega) h1) (EvU.indep (by omega) h2) h3

/-- The work of the triage identity `△ (△ △ △) △` on a tree. -/
def idCost : Tree → Nat
  | leaf => 1
  | stem _ => 2
  | fork _ _ => 3

theorem idTr_evalU (v : Tree) : EvalU (fork (fork leaf leaf) leaf) v v (idCost v) 0 0 := by
  cases v with
  | leaf => exact .tleaf _ _ _
  | stem u => exact .tstem (.leaf u)
  | fork u w => exact .tfork (.leaf u) (.stem u w)

/-- The work a `lamA` closure adds to its body; it depends on the argument only
through the triage identity at each use of the variable. -/
def ovA : Expr (Option V) → Tree → Nat
  | var none, v => idCost v
  | var (some _), _ => 1
  | const _, _ => 1
  | app p q, v => ovA p v + ovA q v + 1

theorem ovA_indep : ∀ {e : Expr (Option V)}, occ e = 0 → ∀ v v', ovA e v = ovA e v'
  | var none, h, _, _ => by simp [occ] at h
  | var (some _), _, _, _ => rfl
  | const _, _, _, _ => rfl
  | app p q, h, v, v' => by
    simp only [occ] at h
    simp only [ovA, ovA_indep (e := p) (by omega) v v', ovA_indep (e := q) (by omega) v v']

theorem ecopies_zero_of_occ {e : Expr (Option V)} (h : occ e = 0) : ecopies e = 0 := by
  rcases ecopies_le e with h' | h' <;> omega

/-- **A compiled closure copies its argument only where its body uses it on
both sides.** Running `lamA ρ e` on `v` has the work of the body plus `ovA e v`,
its copies plus one per application node that uses the variable on both sides,
and its volume plus `size v` for each of them. Every other S step of the
closure has a branch that does not use the variable, which is uniform, so it
is not counted. -/
theorem lamA_evalU {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n c w : Nat},
    EvU (ext ρ v) e r n c w →
    EvalU (lamA ρ e) v r (n + ovA e v) (c + ecopies e) (w + ecopies e * size v) := by
  intro e
  induction e with
  | var x =>
    intro v r n c w h
    cases x with
    | none =>
      cases h
      exact (idTr_evalU v).cast (by simp [ovA]) (by simp [ecopies]) (by simp [ecopies])
    | some x =>
      cases h
      exact (EvalU.k _ _).cast (by simp [ovA]) (by simp [ecopies]) (by simp [ecopies])
  | const a =>
    intro v r n c w h
    cases h
    exact (EvalU.k _ _).cast (by simp [ovA]) (by simp [ecopies]) (by simp [ecopies])
  | app p q ihp ihq =>
    intro v r n c w h
    cases h with
    | @app _ _ a b _ n1 n2 n3 c1 c2 c3 w1 w2 w3 h1 h2 h3 =>
      have hp := ihp h1
      have hq := ihq h2
      by_cases hb : 0 < occ p ∧ 0 < occ q
      · have he : ecopies (app p q) = ecopies p + ecopies q + 1 := by
          simp [ecopies, hb.1, hb.2]
        refine (EvalU.s hp hq h3).cast ?_ ?_ ?_
        · simp only [ovA]; omega
        · rw [he]; omega
        · rw [he, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      · have he : ecopies (app p q) = ecopies p + ecopies q := by
          simp [ecopies, hb]
        by_cases hp0 : occ p = 0
        · have e0 := ecopies_zero_of_occ hp0
          have hu : ∀ z', EvalU (lamA ρ p) z' a (n1 + ovA p v) c1 w1 := by
            intro z'
            have := ihp (EvU.indep hp0 h1 : EvU (ext ρ z') p a n1 c1 w1)
            rw [ovA_indep hp0 z' v, e0] at this
            simpa using this
          refine (EvalU.sl hu hq h3).cast ?_ ?_ ?_
          · simp only [ovA]; omega
          · rw [he, e0]; omega
          · rw [he, e0, Nat.add_mul]; omega
        · have hq0 : occ q = 0 := by omega
          have e0 := ecopies_zero_of_occ hq0
          have hu : ∀ z', EvalU (lamA ρ q) z' b (n2 + ovA q v) c2 w2 := by
            intro z'
            have := ihq (EvU.indep hq0 h2 : EvU (ext ρ z') q b n2 c2 w2)
            rw [ovA_indep hq0 z' v, e0] at this
            simpa using this
          refine (EvalU.sr hp hu h3).cast ?_ ?_ ?_
          · simp only [ovA]; omega
          · rw [he, e0]; omega
          · rw [he, e0, Nat.add_mul]; omega

/-- Building a `lamA` closure copies nothing. -/
theorem absA_evU (ρ : V → Tree) : ∀ e : Expr (Option V), ∃ n, EvU ρ (absA e) (lamA ρ e) n 0 0
  | var none => ⟨0, .const _⟩
  | var (some x) => ⟨_, .app (.const _) (.var x) (EvalU.stem _ _)⟩
  | const _ => ⟨0, .const _⟩
  | app p q => by
    obtain ⟨n1, h1⟩ := absA_evU ρ p
    obtain ⟨n2, h2⟩ := absA_evU ρ q
    exact ⟨_, .app (.app (.const _) (.app (.const _) h1 (EvalU.leaf _)) (EvalU.leaf _)) h2
      (EvalU.stem _ _)⟩

/-- Building a triage closure copies only what building its branches does. -/
theorem tri_evU {ρ : V → Tree} {w x y : Expr V} {w' x' y' : Tree}
    {nw nx ny cw cx cy vw vx vy : Nat}
    (hw : EvU ρ w w' nw cw vw) (hx : EvU ρ x x' nx cx vx) (hy : EvU ρ y y' ny cy vy) :
    ∃ n, EvU ρ (Expr.tri w x y) (fork (fork w' x') y') n (cw + cx + cy) (vw + vx + vy) :=
  ⟨_, (EvU.app (.app (.const _) (.app (.app (.const _) hw (EvalU.leaf _)) hx (EvalU.stem _ _))
    (EvalU.leaf _)) hy (EvalU.stem _ _)).cast rfl (by omega) (by omega)⟩

end Expr

namespace CopyIter
open Expr

/-! ## Compilation with the affine bracket abstraction -/

/-- Compile a term of `Tree.CopyTyped` with `Expr.absA`. -/
def compileA : {V : Type} → CopyTyped.Tm V → Expr V
  | _, .var x => .var x
  | _, .const t => .const t
  | _, .app a b => .app (compileA a) (compileA b)
  | _, .lam e => absA (compileA e)
  | _, .tri w x y => Expr.tri (compileA w) (compileA x) (compileA y)

/-- The occurrences of variables in the compiled expression are those of the
term. -/
theorem vcount_compileA : ∀ {V : Type} (e : CopyTyped.Tm V) (P : V → Bool),
    vcount P (compileA e) = CopyTyped.pot (fun x => if P x then 1 else 0) e
  | _, .var x, P => by simp [compileA, vcount, CopyTyped.pot]
  | _, .const _, _ => rfl
  | _, .app a b, P => by
    simp only [compileA, vcount, CopyTyped.pot, vcount_compileA a P, vcount_compileA b P]
  | _, .lam e, P => by
    simp only [compileA, vcount_absA, CopyTyped.pot, vcount_compileA e (liftP P)]
    exact CopyTyped.pot_congr (by
      intro x
      cases x with
      | none => simp [liftP, CopyTyped.extN]
      | some y => rfl) e
  | _, .tri w x y, P => by
    simp only [compileA, Expr.tri, vcount, CopyTyped.pot, vcount_compileA w P,
      vcount_compileA x P, vcount_compileA y P]
    simp

/-- **The bound variable occurs in the compiled body as often as in the term.** -/
theorem occ_compileA {V : Type} (e : CopyTyped.Tm (Option V)) : occ (compileA e) = CopyTyped.uses e := by
  rw [occ_eq_vcount, vcount_compileA, CopyTyped.uses]
  exact CopyTyped.pot_congr (by intro x; cases x <;> simp [CopyTyped.extN]) e

/-! ## Types and realizability -/

/-- Types: trees carrying `k` units of potential per node, and functions. -/
inductive Ty where
  | data : Nat → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- `Real A n t`: `t` realizes `A`, and `n` pays for the volume copied by using
`t` once, together with the potential of what that use returns. A tree of type
`data k` needs potential `k` per node. -/
def Real : Ty → Nat → Tree → Prop
  | .data k, n, t => k * size t ≤ n
  | .arr A B, n, f => ∀ m v, Real A m v →
      ∃ r w c vol m', EvalU f v r w c vol ∧ Real B m' r ∧ vol + m' ≤ n + m

theorem Real.mono : ∀ {A : Ty} {n n' : Nat} {t : Tree}, Real A n t → n ≤ n' → Real A n' t
  | .data _, _, _, _, h, hn => Nat.le_trans h hn
  | .arr _ _, _, _, _, h, hn => fun m v hv => by
    obtain ⟨r, w, c, vol, m', hr, hR, hk⟩ := h m v hv
    exact ⟨r, w, c, vol, m', hr, hR, by omega⟩

/-- Subtyping: less potential per node, contravariantly in arguments. -/
inductive Sub : Ty → Ty → Prop where
  | data {k k' : Nat} : k' ≤ k → Sub (.data k) (.data k')
  | arr {A A' B B' : Ty} : Sub A' A → Sub B B' → Sub (.arr A B) (.arr A' B')

theorem Sub.refl : ∀ A : Ty, Sub A A
  | .data _ => .data (Nat.le_refl _)
  | .arr A B => .arr (Sub.refl A) (Sub.refl B)

theorem Real.sub {A A' : Ty} (hs : Sub A A') : ∀ {n : Nat} {t : Tree}, Real A n t → Real A' n t := by
  induction hs with
  | data hk =>
    intro n t h
    exact Nat.le_trans (Nat.mul_le_mul_right _ hk) h
  | arr _ _ ih1 ih2 =>
    intro n t h m v hv
    obtain ⟨r, w, c, vol, m', hr, hR, hk⟩ := h m v (ih1 hv)
    exact ⟨r, w, c, vol, m', hr, ih2 hR, hk⟩

/-! ## Constants -/

/-- A tree that runs on every argument without copying. This is a semantic
condition; the syntactic class `Tree.CopyTyped.Inert` satisfies it at
`data ⊸ B` (`inert_copyFree`). -/
def CopyFree (t : Tree) : Prop := ∀ v, ∃ r, EvalS t v r 0

theorem inert_copyFree {B : CopyTyped.Ty} {t : Tree}
    (h : CopyTyped.Inert (.arr .data B) t) : CopyFree t :=
  h.no_copies

/-- **A copy-free tree realizes `data k ⊸ data j` for `j ≤ k`** with potential
`j · |t|`: it copies nothing, and its result is no larger than the program's size plus the argument's. -/
theorem copyFree_real {t : Tree} (h : CopyFree t) {k j : Nat} (hjk : j ≤ k) :
    Real (.arr (.data k) (.data j)) (j * size t) t := by
  intro m v hv
  obtain ⟨r, hr⟩ := h v
  obtain ⟨n, hn⟩ := hr.evalU_zero rfl
  have hs := (hn.linear_of_no_copies).2
  refine ⟨r, n, 0, 0, j * size r, hn, Nat.le_refl _, ?_⟩
  have h1 := Nat.mul_le_mul_left j hs
  have h2 : j * size v ≤ k * size v := Nat.mul_le_mul_right _ hjk
  simp only [Real] at hv
  rw [Nat.mul_add] at h1
  omega

/-- **`△` realizes pairing** `data k ⊸ data k ⊸ data j` for `j ≤ k`: `△ u v` is
`fork u v`. -/
theorem pair_real {k j : Nat} (hjk : j ≤ k) :
    Real (.arr (.data k) (.arr (.data k) (.data j))) j leaf := by
  intro m u hu
  refine ⟨stem u, 1, 0, 0, j * size u + j, .leaf u, ?_, ?_⟩
  · intro m' v hv
    refine ⟨fork u v, 1, 0, 0, j * size (fork u v), .stem u v, Nat.le_refl _, ?_⟩
    simp only [Real] at hv
    have h2 : j * size v ≤ k * size v := Nat.mul_le_mul_right _ hjk
    simp only [size, Nat.mul_add, Nat.mul_one]
    omega
  · simp only [Real] at hu
    have h2 : j * size u ≤ k * size u := Nat.mul_le_mul_right _ hjk
    omega

/-! ## The iterator

`iterT S` applied to `m` and then `d` applies `S` to `d` once for each leading
stem of `m`. It is the closure `X = λm. tri I (λm' d. w w m' (S d)) (λ_ _. I) m`
with `w := W = λw. X`, so that `W W = X`. In the body `w w m' (S d)` the
variable `w` is used twice: running `W W` copies `W` once, a counted copy of
code whose volume is `size W` (`ww_eval`). The datum `d` is used once, so its
routing copies are uniform and free. -/

section Iter
variable (S : Tree)

/-- `K (K I)`. -/
def kkI : Tree := fork leaf (fork leaf CopyTyped.idTr)

/-- The body `w w m' (S d)`; `d` is the newest variable, then `m'`, `m`, `w`. -/
def iterD : Expr (Option (Option (Option (Option Empty)))) :=
  .app (.app (.app (.var (some (some (some none)))) (.var (some (some (some none)))))
    (.var (some none))) (.app (.const S) (.var none))

/-- The body of `X`: triage on `m`. -/
def iterM : Expr (Option (Option Empty)) :=
  .app (Expr.tri (.const CopyTyped.idTr) (absA (absA (iterD S))) (.const kkI)) (.var none)

/-- `W = λw. X`, closed. -/
def iterW : Tree := lamA ρ0 (absA (iterM S))

/-- **The iterator** `X`, with `w := W`. -/
def iterT : Tree := lamA (ext ρ0 (iterW S)) (iterM S)

/-- The closure `λd. w w m' (S d)` reached on `m = stem m'`. -/
def iterC (m m' : Tree) : Tree := lamA (ext (ext (ext ρ0 (iterW S)) m) m') (iterD S)

/-- What `X m` returns. -/
def iterR : Tree → Tree
  | leaf => CopyTyped.idTr
  | stem m' => iterC S (stem m') m'
  | fork _ _ => CopyTyped.idTr

/-- `iterF f n d = f (⋯ (f d))`, `n` times, applying the first `f` innermost. -/
def iterF (f : Tree → Tree) : Nat → Tree → Tree
  | 0, d => d
  | n + 1, d => iterF f n (f d)

/-- The number of leading stems: `stems (num n) = n`. -/
def stems : Tree → Nat
  | stem t => stems t + 1
  | _ => 0

theorem stems_le_size : ∀ t : Tree, stems t ≤ size t
  | leaf => by simp [stems]
  | stem t => by have := stems_le_size t; simp only [stems, size]; omega
  | fork _ _ => by simp [stems]

theorem stems_num : ∀ n, stems (num n) = n
  | 0 => rfl
  | n + 1 => by simp [num, stems, stems_num n]

/-- The iterator's code is the step plus `955` nodes. -/
theorem size_iterW : size (iterW S) = size S + 955 := by
  simp [iterW, iterM, iterD, lamA, absA, Expr.tri, size, kkI, CopyTyped.idTr]
  omega

theorem ecopies_iterM : ecopies (absA (iterM S)) = 1 := by
  simp [iterM, iterD, absA, Expr.tri, ecopies, occ]
theorem ecopies_iterM' : ecopies (iterM S) = 0 := by
  simp [iterM, iterD, absA, Expr.tri, ecopies, occ]
theorem ecopies_absA_iterD : ecopies (absA (iterD S)) = 0 := by
  simp [iterD, absA, ecopies, occ]
theorem ecopies_iterD : ecopies (iterD S) = 0 := by
  simp [iterD, ecopies, occ]

/-- `W W` evaluates to `X`, copying `W` once. -/
theorem ww_eval : ∃ n, EvalU (iterW S) (iterW S) (iterT S) n 1 (size (iterW S)) := by
  obtain ⟨n, hn⟩ := absA_evU (ext ρ0 (iterW S)) (iterM S)
  have := lamA_evalU (ρ := ρ0) hn
  rw [ecopies_iterM] at this
  exact ⟨_, this.cast rfl (by omega) (by omega)⟩

/-- `X m` returns `iterR m`, copying nothing. -/
theorem X_eval (m : Tree) : ∃ n, EvalU (iterT S) m (iterR S m) n 0 0 := by
  obtain ⟨n1, h1⟩ := absA_evU (ext (ext ρ0 (iterW S)) m) (absA (iterD S))
  obtain ⟨n2, hT⟩ := tri_evU (EvU.const (ρ := ext (ext ρ0 (iterW S)) m) CopyTyped.idTr) h1
    (EvU.const kkI)
  have hTm : ∃ n, EvalU (fork (fork CopyTyped.idTr
      (lamA (ext (ext ρ0 (iterW S)) m) (absA (iterD S)))) kkI) m (iterR S m) n 0 0 := by
    cases m with
    | leaf => exact ⟨_, .tleaf _ _ _⟩
    | stem m' =>
      obtain ⟨n3, h3⟩ := absA_evU (ext (ext (ext ρ0 (iterW S)) (stem m')) m') (iterD S)
      have := lamA_evalU (ρ := ext (ext ρ0 (iterW S)) (stem m')) h3
      rw [ecopies_absA_iterD] at this
      exact ⟨_, .tstem (this.cast rfl (by omega) (by omega))⟩
    | fork u v => exact ⟨_, (EvalU.tfork (.k _ _) (.k _ _)).cast rfl rfl rfl⟩
  obtain ⟨n3, h3⟩ := hTm
  have hb : EvU (ext (ext ρ0 (iterW S)) m) (iterM S) (iterR S m) _ 0 0 :=
    (EvU.app hT (.var none) h3).cast rfl rfl rfl
  have := lamA_evalU (ρ := ext ρ0 (iterW S)) hb
  rw [ecopies_iterM'] at this
  exact ⟨_, this.cast rfl (by omega) (by omega)⟩

/-- One level of the iteration: `iterC (stem m') m'` on `d` copies `W` once,
runs `S` on `d` and continues with `iterR m'` on the result. -/
theorem level_eval {m' d d1 r : Tree} {n1 c1 v1 n2 c2 v2 : Nat}
    (hS : EvalU S d d1 n1 c1 v1) (hrec : EvalU (iterR S m') d1 r n2 c2 v2) :
    ∃ n, EvalU (iterR S (stem m')) d r n (1 + c1 + c2) (size (iterW S) + v1 + v2) := by
  obtain ⟨nW, hW⟩ := ww_eval S
  obtain ⟨nX, hX⟩ := X_eval S m'
  have hb0 : EvU (ext (ext (ext (ext ρ0 (iterW S)) (stem m')) m') d) (iterD S) r
      (0 + 0 + nW + 0 + nX + (0 + 0 + n1) + n2) (0 + 0 + 1 + 0 + 0 + (0 + 0 + c1) + c2)
      (0 + 0 + size (iterW S) + 0 + 0 + (0 + 0 + v1) + v2) := by
    unfold iterD
    exact EvU.app (.app (.app (.var _) (.var _) hW) (.var _) hX) (.app (.const S) (.var _) hS)
      hrec
  have hb : EvU (ext (ext (ext (ext ρ0 (iterW S)) (stem m')) m') d) (iterD S) r _
      (1 + c1 + c2) (size (iterW S) + v1 + v2) := hb0.cast rfl (by omega) (by omega)
  have := lamA_evalU hb
  rw [ecopies_iterD] at this
  exact ⟨_, this.cast rfl (by omega) (by omega)⟩

/-- **The iteration, with potentials.** If every run of `S` on a tree with
potential `j` per node pays its volume and the potential of its result out of
`cs` plus that potential, then `iterR m` does the same with
`(cs + size W) · stems m` in place of `cs`. -/
theorem iter_run {j cs : Nat}
    (hS : ∀ d md, j * size d ≤ md →
      ∃ r w c vol m', EvalU S d r w c vol ∧ j * size r ≤ m' ∧ vol + m' ≤ cs + md) :
    ∀ m d md, j * size d ≤ md →
      ∃ r w c vol m', EvalU (iterR S m) d r w c vol ∧ j * size r ≤ m' ∧
        vol + m' ≤ md + (cs + size (iterW S)) * stems m := by
  intro m
  induction m with
  | leaf =>
    intro d md hd
    exact ⟨d, _, 0, 0, md, idTr_evalU d, hd, by simp [stems]⟩
  | fork u v _ _ =>
    intro d md hd
    exact ⟨d, _, 0, 0, md, idTr_evalU d, hd, by simp [stems]⟩
  | stem m' ih =>
    intro d md hd
    obtain ⟨d1, w1, c1, v1, m1, h1, hd1, hk1⟩ := hS d md hd
    obtain ⟨r, w2, c2, v2, m2, h2, hr, hk2⟩ := ih d1 m1 hd1
    obtain ⟨n, hn⟩ := level_eval S h1 h2
    refine ⟨r, n, _, _, m2, hn, hr, ?_⟩
    simp only [stems, Nat.mul_succ]
    omega

/-- The iteration computes `iterF f (stems m)` when `S` computes `f`. -/
theorem iter_fun (f : Tree → Tree) (hS : ∀ d, ∃ w c vol, EvalU S d (f d) w c vol) :
    ∀ m d, ∃ w c vol, EvalU (iterR S m) d (iterF f (stems m) d) w c vol := by
  intro m
  induction m with
  | leaf => intro d; exact ⟨_, 0, 0, idTr_evalU d⟩
  | fork u v _ _ => intro d; exact ⟨_, 0, 0, idTr_evalU d⟩
  | stem m' ih =>
    intro d
    obtain ⟨w1, c1, v1, h1⟩ := hS d
    obtain ⟨w2, c2, v2, h2⟩ := ih (f d)
    obtain ⟨n, hn⟩ := level_eval S h1 h2
    exact ⟨n, _, _, hn⟩

/-- **The iterator realizes `data k ⊸ data j ⊸ data j`** whenever the step
realizes `data j ⊸ data j` with potential `cs` and `k` pays for one run of the
step and one copy of `W` per stem. -/
theorem iter_real {j cs k : Nat} (hS : Real (.arr (.data j) (.data j)) cs S)
    (hk : cs + size (iterW S) ≤ k) :
    Real (.arr (.data k) (.arr (.data j) (.data j))) 0 (iterT S) := by
  intro mm m hm
  obtain ⟨n, hn⟩ := X_eval S m
  refine ⟨iterR S m, n, 0, 0, mm, hn, ?_, by omega⟩
  intro md d hd
  have hS' : ∀ d md, j * size d ≤ md →
      ∃ r w c vol m', EvalU S d r w c vol ∧ j * size r ≤ m' ∧ vol + m' ≤ cs + md := by
    intro d md hd
    obtain ⟨r, w, c, vol, m', hr, hR, hle⟩ := hS md d hd
    exact ⟨r, w, c, vol, m', hr, hR, hle⟩
  obtain ⟨r, w, c, vol, m', hr, hR, hle⟩ := iter_run S hS' m d md hd
  refine ⟨r, w, c, vol, m', hr, hR, ?_⟩
  simp only [Real] at hm
  have h1 : (cs + size (iterW S)) * stems m ≤ k * size m :=
    Nat.mul_le_mul hk (stems_le_size m)
  omega

/-- **Iterating a copy-free step takes linear time.** For a tree `S` that runs
on every argument without copying, applying `iterT S` to `m` and then to `d`
takes work at most `3 (|iterT S| + |d|) + 2 + 3 (|S| + 956) · |m|`. -/
theorem iter_copyFree_linear (hS : CopyFree S) (m d : Tree) :
    ∃ R r n1 n2, EvalC (iterT S) m R n1 ∧ EvalC R d r n2 ∧
      n1 + n2 ≤ 3 * (size (iterT S) + size d) + 2 + 3 * (size S + 956) * size m := by
  have hR := iter_real S (copyFree_real hS (Nat.le_refl 0)) (k := size (iterW S))
    (by simp)
  obtain ⟨R, n1, c1, v1, m1, h1, hR1, hk1⟩ := hR (size (iterW S) * size m) m (Nat.le_refl _)
  obtain ⟨r, n2, c2, v2, m2, h2, _, hk2⟩ := hR1 0 d (by simp [Real])
  have b1 := h1.cost_le_volume
  have b2 := h2.cost_le_volume
  refine ⟨R, r, n1, n2, h1.evalC, h2.evalC, ?_⟩
  rw [size_iterW] at hk1
  have e : 3 * (size S + 956) * size m = 3 * ((size S + 955) * size m) + 3 * size m := by
    rw [Nat.mul_assoc, Nat.add_mul (size S + 955) 1, Nat.one_mul, Nat.mul_add]
  omega

end Iter

/-! ## The typing judgement -/

/-- Extend a context. -/
def extTy {V : Type} (Γ : V → Ty) (A : Ty) : Option V → Ty
  | none => A
  | some x => Γ x

/-- The empty context. -/
def Γ0 : Empty → Ty := fun e => nomatch e

/-- The compiled step of a closed abstraction `λ.b`. -/
def stepOf (b : CopyTyped.Tm (Option Empty)) : Tree := lamA ρ0 (compileA b)

/-- `Typed Γ e A c`: in context `Γ`, `e` has type `A` with static budget `c`.
A variable of function type is used at most once in the body of its binder
(`lamF`); a variable of type `data k'` may be used `u` times if the argument
carries `k ≥ u · k' + c` per node, `c` the number of application nodes of the
compiled body that use it on both sides (`lamD`). Constants are data, copy-free
trees (`fn`), pairing (`pair`), and iterators of closed typed steps
(`iter`). -/
inductive Typed : {V : Type} → (V → Ty) → CopyTyped.Tm V → Ty → Nat → Prop where
  | var {V : Type} {Γ : V → Ty} (x : V) : Typed Γ (.var x) (Γ x) 0
  | data {V : Type} {Γ : V → Ty} (t : Tree) (k : Nat) : Typed Γ (.const t) (.data k) (k * size t)
  | fn {V : Type} {Γ : V → Ty} {t : Tree} {k j : Nat} : CopyFree t → j ≤ k →
      Typed Γ (.const t) (.arr (.data k) (.data j)) (j * size t)
  | pair {V : Type} {Γ : V → Ty} {k j : Nat} : j ≤ k →
      Typed Γ (.const leaf) (.arr (.data k) (.arr (.data k) (.data j))) j
  | app {V : Type} {Γ : V → Ty} {e1 e2 : CopyTyped.Tm V} {A B : Ty} {c1 c2 : Nat} :
      Typed Γ e1 (.arr A B) c1 → Typed Γ e2 A c2 → Typed Γ (.app e1 e2) B (c1 + c2)
  | lamF {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm (Option V)} {A1 A2 B : Ty} {c : Nat} :
      Typed (extTy Γ (.arr A1 A2)) e B c → CopyTyped.uses e ≤ 1 →
      Typed Γ (.lam e) (.arr (.arr A1 A2) B) c
  | lamD {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm (Option V)} {k k' : Nat} {B : Ty} {c : Nat} :
      Typed (extTy Γ (.data k')) e B c → CopyTyped.uses e * k' + ecopies (compileA e) ≤ k →
      Typed Γ (.lam e) (.arr (.data k) B) c
  | tri {V : Type} {Γ : V → Ty} {w x y : CopyTyped.Tm V} {k : Nat} {B : Ty} {cw cx cy : Nat} :
      Typed Γ w B cw → Typed Γ x (.arr (.data k) B) cx →
      Typed Γ y (.arr (.data k) (.arr (.data k) B)) cy →
      Typed Γ (.tri w x y) (.arr (.data k) B) (cw + cx + cy)
  | iter {V : Type} {Γ : V → Ty} {b : CopyTyped.Tm (Option Empty)} {j k cs : Nat} :
      Typed Γ0 (.lam b) (.arr (.data j) (.data j)) cs → cs + size (iterW (stepOf b)) ≤ k →
      Typed Γ (.const (iterT (stepOf b))) (.arr (.data k) (.arr (.data j) (.data j))) 0
  | sub {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm V} {A A' : Ty} {c c' : Nat} :
      Typed Γ e A c → Sub A A' → c ≤ c' → Typed Γ e A' c'

/-! ## The fundamental lemma -/

theorem tri_real_u {k : Nat} {B : Ty} {w x y : Tree} {mw mx my : Nat} (hw : Real B mw w)
    (hx : Real (.arr (.data k) B) mx x) (hy : Real (.arr (.data k) (.arr (.data k) B)) my y) :
    Real (.arr (.data k) B) (mw + mx + my) (fork (fork w x) y) := by
  intro m v hv
  simp only [Real] at hv
  cases v with
  | leaf => exact ⟨w, 1, 0, 0, mw, .tleaf _ _ _, hw, by omega⟩
  | stem u =>
    obtain ⟨r, n, c, vol, m', hr, hR, hk⟩ := hx (k * size u) u (Nat.le_refl _)
    refine ⟨r, n + 1, c, vol, m', .tstem hr, hR, ?_⟩
    simp only [size, Nat.mul_add] at hv
    omega
  | fork u v =>
    obtain ⟨r1, n1, c1, v1, m1, h1, hR1, hk1⟩ := hy (k * size u) u (Nat.le_refl _)
    obtain ⟨r, n2, c2, v2, m2, h2, hR, hk2⟩ := hR1 (k * size v) v (Nat.le_refl _)
    refine ⟨r, n1 + n2 + 1, c1 + c2, v1 + v2, m2, .tfork h1 h2, hR, ?_⟩
    simp only [size, Nat.mul_add] at hv
    omega

/-- **The fundamental lemma.** If every variable's value realizes its type
with the given potential, a typed term evaluates, and the volume it copies
plus the potential of its value are at most its budget plus the potential it
draws from the context, counted once per occurrence. -/
theorem Typed.sound {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm V} {A : Ty} {c : Nat}
    (h : Typed Γ e A c) :
    ∀ (ρ : V → Tree) (μ : V → Nat), (∀ x, Real (Γ x) (μ x) (ρ x)) →
      ∃ r n k vol m, EvU ρ (compileA e) r n k vol ∧ Real A m r ∧
        vol + m ≤ c + CopyTyped.pot μ e := by
  induction h with
  | var x =>
    intro ρ μ hρ
    exact ⟨ρ x, 0, 0, 0, μ x, .var x, hρ x, by simp [CopyTyped.pot]⟩
  | data t k =>
    intro ρ μ _
    exact ⟨t, 0, 0, 0, k * size t, .const t, Nat.le_refl _, by simp [CopyTyped.pot]⟩
  | fn hf hjk =>
    intro ρ μ _
    exact ⟨_, 0, 0, 0, _, .const _, copyFree_real hf hjk, by simp [CopyTyped.pot]⟩
  | pair hjk =>
    intro ρ μ _
    exact ⟨_, 0, 0, 0, _, .const _, pair_real hjk, by simp [CopyTyped.pot]⟩
  | app _ _ ih1 ih2 =>
    intro ρ μ hρ
    obtain ⟨f, n1, k1, v1, m1, h1, hf, hk1⟩ := ih1 ρ μ hρ
    obtain ⟨v, n2, k2, v2, m2, h2, hv, hk2⟩ := ih2 ρ μ hρ
    obtain ⟨r, n3, k3, v3, m3, h3, hr, hk3⟩ := hf m2 v hv
    refine ⟨r, _, _, v1 + v2 + v3, m3, .app h1 h2 h3, hr, ?_⟩
    simp only [CopyTyped.pot]
    omega
  | @lamF V Γ e A1 A2 B c _ hu ih =>
    intro ρ μ hρ
    obtain ⟨nb, hb⟩ := absA_evU ρ (compileA e)
    refine ⟨lamA ρ (compileA e), nb, 0, 0, c + CopyTyped.pot (CopyTyped.extN μ 0) e, hb, ?_,
      by simp [CopyTyped.pot]⟩
    intro mv v hv
    have henv : ∀ x, Real (extTy Γ (.arr A1 A2) x) (CopyTyped.extN μ mv x) (ext ρ v x) := by
      intro x
      cases x with
      | none => exact hv
      | some x => exact hρ x
    obtain ⟨r, n, k, vol, m', hr, hR, hk⟩ := ih (ext ρ v) (CopyTyped.extN μ mv) henv
    have he : ecopies (compileA e) = 0 := ecopies_affine (by rw [occ_compileA]; exact hu)
    have hl := lamA_evalU hr
    rw [he] at hl
    refine ⟨r, _, _, _, m', hl, hR, ?_⟩
    rw [CopyTyped.pot_extN] at hk
    have := Nat.mul_le_mul_left mv hu
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_one] at hk this ⊢
    omega
  | @lamD V Γ e k k' B c _ hk ih =>
    intro ρ μ hρ
    obtain ⟨nb, hb⟩ := absA_evU ρ (compileA e)
    refine ⟨lamA ρ (compileA e), nb, 0, 0, c + CopyTyped.pot (CopyTyped.extN μ 0) e, hb, ?_,
      by simp [CopyTyped.pot]⟩
    intro mv v hv
    simp only [Real] at hv
    have henv : ∀ x, Real (extTy Γ (.data k') x)
        (CopyTyped.extN μ (k' * size v) x) (ext ρ v x) := by
      intro x
      cases x with
      | none => exact Nat.le_refl _
      | some x => exact hρ x
    obtain ⟨r, n, kk, vol, m', hr, hR, hle⟩ := ih (ext ρ v) (CopyTyped.extN μ (k' * size v)) henv
    have hl := lamA_evalU hr
    refine ⟨r, _, _, _, m', hl, hR, ?_⟩
    rw [CopyTyped.pot_extN] at hle
    have h1 := Nat.mul_le_mul_right (size v) hk
    have e1 : k' * size v * CopyTyped.uses e = CopyTyped.uses e * k' * size v := by
      rw [Nat.mul_comm (k' * size v), Nat.mul_assoc]
    rw [Nat.add_mul] at h1
    omega
  | tri _ _ _ ihw ihx ihy =>
    intro ρ μ hρ
    obtain ⟨w', nw, kw, vw, mw, hw, hRw, hkw⟩ := ihw ρ μ hρ
    obtain ⟨x', nx, kx, vx, mx, hx, hRx, hkx⟩ := ihx ρ μ hρ
    obtain ⟨y', ny, ky, vy, my, hy, hRy, hky⟩ := ihy ρ μ hρ
    obtain ⟨n, hn⟩ := tri_evU hw hx hy
    refine ⟨_, n, _, _, mw + mx + my, hn, tri_real_u hRw hRx hRy, ?_⟩
    simp only [CopyTyped.pot]
    omega
  | @iter V Γ b j k cs _ hk ih =>
    intro ρ μ _
    obtain ⟨r, n, kk, vol, m, hr, hR, hle⟩ :=
      ih ρ0 (fun e => nomatch e) (fun e => nomatch e)
    rw [CopyTyped.pot_closed] at hle
    have er : r = stepOf b := hr.ev.det (absA_ev ρ0 (compileA b))
    subst er
    have hS : Real (.arr (.data j) (.data j)) cs (stepOf b) := hR.mono (by omega)
    exact ⟨_, 0, 0, 0, 0, .const _, iter_real (stepOf b) hS hk, by simp [CopyTyped.pot]⟩
  | sub _ hs hc ih =>
    intro ρ μ hρ
    obtain ⟨r, n, k, vol, m, hr, hR, hle⟩ := ih ρ μ hρ
    exact ⟨r, n, k, vol, m, hr, Real.sub hs hR, by omega⟩

/-! ## Closed programs run in linear time -/

/-- **A typed closed program of type `data k ⊸ B` copies at most `c + k |x|`
volume on the input `x`.** Its compiled expression evaluates to a tree `P`,
and `P` runs on every input. -/
theorem closed_volume {p : CopyTyped.Tm Empty} {k c : Nat} {B : Ty}
    (h : Typed Γ0 p (.arr (.data k) B) c) :
    ∃ P, (∃ n e vol, EvU ρ0 (compileA p) P n e vol) ∧
      ∀ x, ∃ r n e vol, EvalU P x r n e vol ∧ vol ≤ c + k * size x := by
  obtain ⟨P, n, e, vol, m, hP, hR, hle⟩ :=
    h.sound ρ0 (fun e => nomatch e) (fun e => nomatch e)
  rw [CopyTyped.pot_closed] at hle
  refine ⟨P, ⟨n, e, vol, hP⟩, fun x => ?_⟩
  obtain ⟨r, w, c', vol', m', hr, _, hk⟩ := hR (k * size x) x (Nat.le_refl _)
  exact ⟨r, w, c', vol', hr, by omega⟩

/-- **So it runs in linear time.** Work plus three times the result's size is
at most `3 (|P| + |x|) + 1 + 3 (c + k |x|)`. -/
theorem closed_linear {p : CopyTyped.Tm Empty} {k c : Nat} {B : Ty}
    (h : Typed Γ0 p (.arr (.data k) B) c) :
    ∃ P, (∃ n e vol, EvU ρ0 (compileA p) P n e vol) ∧
      ∀ x, ∃ r n, EvalC P x r n ∧
        n + 3 * size r ≤ 3 * (size P + size x) + 1 + 3 * (c + k * size x) := by
  obtain ⟨P, hP, hx⟩ := closed_volume h
  refine ⟨P, hP, fun x => ?_⟩
  obtain ⟨r, n, e, vol, hr, hv⟩ := hx x
  have := hr.cost_le_volume
  exact ⟨r, n, hr.evalC, by omega⟩

/-- **The result of a typed closed program is linear in its input**: at most
`|P| + |x| + c + k |x|`. So no typed program maps the pair of numerals
`(num a, num b)` to `num (a · b)`. -/
theorem closed_size {p : CopyTyped.Tm Empty} {k c : Nat} {B : Ty}
    (h : Typed Γ0 p (.arr (.data k) B) c) :
    ∃ P, (∃ n e vol, EvU ρ0 (compileA p) P n e vol) ∧
      ∀ x, ∃ r n, EvalC P x r n ∧ size r ≤ size P + size x + (c + k * size x) := by
  obtain ⟨P, hP, hx⟩ := closed_volume h
  refine ⟨P, hP, fun x => ?_⟩
  obtain ⟨r, n, e, vol, hr, hv⟩ := hx x
  have := hr.size_le_volume
  exact ⟨r, n, hr.evalC, by omega⟩

/-- **No typed program multiplies numerals.** If a typed closed program of type
`data k ⊸ B` compiles to `P`, then `P` does not map every pair
`fork (num a) (num b)` to `num (a · b)`: by `closed_size` its result is linear in
its input. -/
theorem mult_not_typed {p : CopyTyped.Tm Empty} {k c : Nat} {B : Ty}
    (h : Typed Γ0 p (.arr (.data k) B) c) {P : Tree}
    (hP : ∃ n e vol, EvU ρ0 (compileA p) P n e vol) :
    ¬ ∀ a b, Eval P (fork (num a) (num b)) (num (a * b)) := by
  intro hm
  obtain ⟨P', ⟨n', e', vol', hP'⟩, hx⟩ := closed_size h
  obtain ⟨n, e, vol, hP⟩ := hP
  have eP : P = P' := hP.ev.det hP'.ev
  subst eP
  obtain ⟨N, hNdef⟩ : ∃ N, N = size P + c + 2 * k + 4 := ⟨_, rfl⟩
  obtain ⟨r, n1, hr, hle⟩ := hx (fork (num N) (num N))
  have er : r = num (N * N) := hr.eval.det (hm N N)
  subst er
  simp only [size, size_num] at hle
  have e1 : N * N = N * size P + N * c + 2 * (k * N) + 4 * N := by
    calc N * N = N * (size P + c + 2 * k + 4) := by rw [← hNdef]
      _ = N * size P + N * c + N * (2 * k) + N * 4 := by simp only [Nat.mul_add]
      _ = N * size P + N * c + 2 * (k * N) + 4 * N := by
          rw [Nat.mul_left_comm, Nat.mul_comm N k, Nat.mul_comm N 4]
  have e2 : k * (N + 1 + (N + 1) + 1) = 2 * (k * N) + 3 * k := by
    simp only [Nat.mul_add, Nat.mul_one]; omega
  have hN : 1 ≤ N := by omega
  have e3 : size P ≤ N * size P := Nat.le_mul_of_pos_left _ hN
  have e3' : c ≤ N * c := Nat.le_mul_of_pos_left _ hN
  omega

/-- For an abstraction the program's tree is its compiled closure. -/
theorem closed_lam_linear {b : CopyTyped.Tm (Option Empty)} {k c : Nat} {B : Ty}
    (h : Typed Γ0 (.lam b) (.arr (.data k) B) c) (x : Tree) :
    ∃ r n, EvalC (stepOf b) x r n ∧
      n + 3 * size r ≤ 3 * (size (stepOf b) + size x) + 1 + 3 * (c + k * size x) := by
  obtain ⟨P, ⟨n, e, vol, hP⟩, hx⟩ := closed_linear h
  have eP : P = stepOf b := hP.ev.det (absA_ev ρ0 (compileA b))
  subst eP
  exact hx x

/-! ## Examples

Two copy-free constants that take a pair apart, and a triage step that moves
to the right subtree. -/

/-- `fst = △ (△ △ (K △)) K`: on `fork u v` it returns `u`. -/
def fstT : Tree := fork (fork leaf (fork leaf leaf)) (stem leaf)
/-- `snd = △ (△ △ (K △)) (K I)`: on `fork u v` it returns `v`. -/
def sndT : Tree := fork (fork leaf (fork leaf leaf)) (fork leaf CopyTyped.idTr)
/-- `right = △ (△ △ I) (K I)`: `stem u ↦ u`, `fork u v ↦ v`. -/
def rightT : Tree := fork (fork leaf CopyTyped.idTr) (fork leaf CopyTyped.idTr)

theorem idTr_copyFree : CopyFree CopyTyped.idTr := fun v => ⟨v, id_affine v⟩

theorem fstT_copyFree : CopyFree fstT := by
  intro v
  cases v with
  | leaf => exact ⟨_, .tleaf _ _ _⟩
  | stem u => exact ⟨_, .tstem (.k _ _)⟩
  | fork u w => exact ⟨_, .tfork (.stem _ _) (.k _ _)⟩

theorem sndT_copyFree : CopyFree sndT := by
  intro v
  cases v with
  | leaf => exact ⟨_, .tleaf _ _ _⟩
  | stem u => exact ⟨_, .tstem (.k _ _)⟩
  | fork u w => exact ⟨_, (EvalS.tfork (.k _ _) (id_affine w)).cast (by omega)⟩

theorem rightT_copyFree : CopyFree rightT := by
  intro v
  cases v with
  | leaf => exact ⟨_, .tleaf _ _ _⟩
  | stem u => exact ⟨_, .tstem (id_affine u)⟩
  | fork u w => exact ⟨_, (EvalS.tfork (.k _ _) (id_affine w)).cast (by omega)⟩

/-- The step `λd. △ d`. -/
def succStep : CopyTyped.Tm (Option Empty) := .app (.const leaf) (.var none)
/-- The step `λd. right d`. -/
def rightStep : CopyTyped.Tm (Option Empty) := .app (.const rightT) (.var none)

theorem step_typed {t : Tree} (ht : CopyFree t) :
    Typed Γ0 (.lam (.app (.const t) (.var none))) (.arr (.data 0) (.data 0)) 0 := by
  have hb : Typed (extTy Γ0 (.data 0)) (.app (.const t) (.var none)) (.data 0) (0 * size t + 0) :=
    .app (.fn ht (Nat.le_refl 0)) (.var none)
  refine .lamD (k' := 0) (.sub hb (Sub.refl _) (by simp)) ?_
  show CopyTyped.uses (V := Empty) (.app (.const t) (.var none)) * 0 +
    ecopies (compileA (V := Option Empty) (.app (.const t) (.var none))) ≤ 0
  simp [CopyTyped.uses, CopyTyped.pot, CopyTyped.extN, compileA, ecopies, occ]

theorem leaf_copyFree : CopyFree leaf := fun v => ⟨_, .leaf v⟩

/-- `λx. iterT S (fst x) (snd x)`, for the compiled step `S`. -/
def iterProg (S : Tree) : CopyTyped.Tm Empty :=
  .lam (.app (.app (.const (iterT S)) (.app (.const fstT) (.var none)))
    (.app (.const sndT) (.var none)))

theorem iterProg_ecopies (T : Tree) :
    ecopies (compileA (V := Option Empty) (.app (.app (.const T) (.app (.const fstT) (.var none)))
      (.app (.const sndT) (.var none)))) = 1 := by
  simp [compileA, ecopies, occ]

theorem iterProg_uses (T : Tree) :
    CopyTyped.uses (V := Empty) (.app (.app (.const T) (.app (.const fstT) (.var none)))
      (.app (.const sndT) (.var none))) = 2 := by
  simp [CopyTyped.uses, CopyTyped.pot, CopyTyped.extN]

theorem iterProg_typed {b : CopyTyped.Tm (Option Empty)} {cs : Nat}
    (hs : Typed Γ0 (.lam b) (.arr (.data 0) (.data 0)) cs) :
    Typed Γ0 (iterProg (stepOf b))
      (.arr (.data (2 * (cs + size (iterW (stepOf b)))  + 1)) (.data 0))
      ((cs + size (iterW (stepOf b))) * size fstT) := by
  have hit : Typed (extTy Γ0 (.data (cs + size (iterW (stepOf b)))))
      (.const (iterT (stepOf b)))
      (.arr (.data (cs + size (iterW (stepOf b)))) (.arr (.data 0) (.data 0))) 0 :=
    .iter hs (Nat.le_refl _)
  have hb := Typed.app (.app hit (.app (.fn fstT_copyFree (Nat.le_refl _)) (.var none)))
    (.app (.fn (k := cs + size (iterW (stepOf b))) sndT_copyFree (Nat.zero_le _)) (.var none))
  refine .lamD (k' := cs + size (iterW (stepOf b))) (.sub hb (Sub.refl _) (by simp)) ?_
  rw [iterProg_ecopies, iterProg_uses]
  omega

/-- Addition: `λx. iterT △ (fst x) (snd x)`. -/
def addProg : CopyTyped.Tm Empty := iterProg (stepOf succStep)
/-- Walking down the right spine: `λx. iterT right (fst x) (snd x)`. -/
def rightProg : CopyTyped.Tm Empty := iterProg (stepOf rightStep)

theorem addProg_typed :
    Typed Γ0 addProg (.arr (.data (2 * (0 + size (iterW (stepOf succStep))) + 1)) (.data 0))
      ((0 + size (iterW (stepOf succStep))) * size fstT) :=
  iterProg_typed (step_typed leaf_copyFree)

theorem rightProg_typed :
    Typed Γ0 rightProg (.arr (.data (2 * (0 + size (iterW (stepOf rightStep))) + 1)) (.data 0))
      ((0 + size (iterW (stepOf rightStep))) * size fstT) :=
  iterProg_typed (step_typed rightT_copyFree)

/-- The compiled programs. -/
def addT : Tree := stepOf (match addProg with | .lam b => b | _ => .var none)
def rightProgT : Tree := stepOf (match rightProg with | .lam b => b | _ => .var none)

/-- **Addition runs**: `2 + 3 = 5` and `0 + 4 = 4`. -/
theorem addProg_spec :
    ap 400 addT (fork (num 2) (num 3)) = some (num 5) ∧
    ap 400 addT (fork (num 0) (num 4)) = some (num 4) := by
  decide

/-- **Walking the right spine of code**: two steps down `Tree.isForkT`, and one
step down the compiled program itself, an S-closure `△ (△ p) q`, giving `q`. -/
theorem rightProg_spec :
    ap 400 rightProgT (fork (num 2) isForkT) = some (fork leaf tt) ∧
    ∃ p q, rightProgT = fork (stem p) q ∧ ap 400 rightProgT (fork (num 1) rightProgT) = some q := by
  refine ⟨by decide, _, _, rfl, by decide⟩

/-- **The linear bound for addition**, instantiated: on every input `x`, the
work is at most `3 (|addT| + |x|) + 1 + 3 (c + (2 s + 1) |x|)`, with `s` the size
of the iterator's code and `c = s · |fst|`. -/
theorem addProg_linear (x : Tree) :
    ∃ r n, EvalC addT x r n ∧
      n + 3 * size r ≤ 3 * (size addT + size x) + 1 +
        3 * ((0 + size (iterW (stepOf succStep))) * size fstT +
          (2 * (0 + size (iterW (stepOf succStep))) + 1) * size x) :=
  closed_lam_linear addProg_typed x

/-! ## The coefficient condition cannot be dropped

The step `λd. △ d d` builds `fork d d`. It is typed, at `data (2j+1) ⊸ data j`:
the argument is used twice, and one application node uses it on both sides.
Iterated, it doubles the size at every level. If it had a type
`data j ⊸ data j`, the iteration rule would type its iterator, and the
fundamental lemma would bound the size of the iterate linearly. -/

/-- `λd. △ d d`. -/
def dblStep : CopyTyped.Tm (Option Empty) :=
  .app (.app (.const leaf) (.var none)) (.var none)

theorem dblStep_typed (j : Nat) :
    Typed Γ0 (.lam dblStep) (.arr (.data (2 * j + 1)) (.data j)) j := by
  have hb : Typed (extTy Γ0 (.data j)) dblStep (.data j) (j + 0 + 0) :=
    .app (.app (.pair (Nat.le_refl j)) (.var none)) (.var none)
  refine .lamD (k' := j) (.sub hb (Sub.refl _) (by simp)) ?_
  have e1 : ecopies (compileA dblStep) = 1 := by simp [dblStep, compileA, ecopies, occ]
  have e2 : CopyTyped.uses dblStep = 2 := by
    simp [dblStep, CopyTyped.uses, CopyTyped.pot, CopyTyped.extN]
  rw [e1, e2]
  omega

theorem dbl_eval (d : Tree) : ∃ w c vol, EvalU (stepOf dblStep) d (fork d d) w c vol := by
  have hb : EvU (ext ρ0 d) (compileA dblStep) (fork d d) 2 0 0 :=
    (EvU.app (.app (.const leaf) (.var none) (EvalU.leaf d)) (.var none) (EvalU.stem d d)).cast
      rfl rfl rfl
  exact ⟨_, _, _, lamA_evalU hb⟩

theorem size_dbl_iter : ∀ (n : Nat) (d : Tree),
    2 ^ n * size d ≤ size (iterF (fun d => fork d d) n d)
  | 0, d => by simp [iterF]
  | n + 1, d => by
    show 2 ^ (n + 1) * size d ≤ size (iterF (fun d => fork d d) n (fork d d))
    have := size_dbl_iter n (fork d d)
    simp only [size] at this
    rw [Nat.pow_succ]
    have h2 : 2 ^ n * 2 * size d ≤ 2 ^ n * (size d + size d + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Iterating the doubling step `n` times yields a tree of size at least
`2^n`.** -/
theorem dbl_iter_size (n : Nat) :
    ∃ R r n1 n2 c2 v2, EvalU (iterT (stepOf dblStep)) (num n) R n1 0 0 ∧
      EvalU R leaf r n2 c2 v2 ∧ 2 ^ n ≤ size r := by
  obtain ⟨n1, h1⟩ := X_eval (stepOf dblStep) (num n)
  obtain ⟨w, c, vol, h⟩ := iter_fun (stepOf dblStep) (fun d => fork d d) dbl_eval (num n) leaf
  rw [stems_num] at h
  have := size_dbl_iter n leaf
  simp only [size, Nat.mul_one] at this
  exact ⟨_, _, n1, w, c, vol, h1, h, this⟩

/-- **The doubling step has no type `data j ⊸ data j`.** If it had one, the
iteration rule would type its iterator, and by the fundamental lemma the `n`-th
iterate on a leaf would have size linear in `n`; it has size at least `2^n`. -/
theorem dbl_not_iterable (j c : Nat) :
    ¬ Typed Γ0 (.lam dblStep) (.arr (.data j) (.data j)) c := by
  intro h
  let S := stepOf dblStep
  let k := c + size (iterW S)
  have hit : Typed Γ0 (.const (iterT S)) (.arr (.data k) (.arr (.data j) (.data j))) 0 :=
    .iter h (Nat.le_refl _)
  obtain ⟨T, _, _, _, m0, hT, hR, hle⟩ := hit.sound ρ0 (fun e => nomatch e) (fun e => nomatch e)
  simp only [CopyTyped.pot] at hle
  cases hT
  obtain ⟨n, hn⟩ := CopyTyped.exists_lt_two_pow (k + 1)
    (size (iterT S) + 2 + 3 * k + j + 1)
  obtain ⟨R, w1, c1, v1, m1, h1, hR1, hk1⟩ := hR (k * size (num n)) (num n) (Nat.le_refl _)
  obtain ⟨r, w2, c2, v2, m2, h2, _, hk2⟩ := hR1 (j * size leaf) leaf (Nat.le_refl _)
  -- the results are the iterate
  obtain ⟨nX, hX⟩ := X_eval S (num n)
  have eR : R = iterR S (num n) := (h1.evalC.det hX.evalC).1
  subst eR
  obtain ⟨w3, c3, v3, h3⟩ := iter_fun S (fun d => fork d d) dbl_eval (num n) leaf
  have er : r = iterF (fun d => fork d d) (stems (num n)) leaf := (h2.evalC.det h3.evalC).1
  rw [stems_num] at er
  subst er
  have hs1 := h1.size_le_volume
  have hs2 := h2.size_le_volume
  have hbig := size_dbl_iter n leaf
  rw [size_num] at hs1 hk1
  simp only [size, Nat.mul_one] at hs2 hk2 hbig
  have : k * (n + 1) = k * n + k := by rw [Nat.mul_succ]
  have : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
  omega

end CopyIter
end Tree
end TreeCalculus

/-
# The verdict topology: budgets on possibly infinite trees

Two finite trees agree to depth `n` (`gcAgree`, `GatCost`) when they have the
same nodes down to depth `n`. On finite trees the resulting (ultra)metric is
discrete: a tree agrees to its own height only with itself, so every finite
tree is an isolated point and every set is open. The interesting topology
lives on the completion, the possibly infinite trees. Here they are coherent
sequences of finite approximations: a point `x : gnbPt` gives a finite tree
`x.ap n` for every `n`, with `x.ap n` and `x.ap (n + 1)` agreeing to depth `n`.
Two points are close to depth `n` (`gnbNear n x y`) when their `n`-th
approximations agree to depth `n`; this is the depth topology. Open sets
(`gnbOpen`) are those containing a neighbourhood of each of their points, and
they are automatically closed under the equivalence "close to every depth"
(`gnbOpen_sat`). A finite tree `t` is the constant point `gnbFin t`; such
points are isolated up to that equivalence (`gnbFin_isolated`: their
equivalence classes are isolated) and dense (`gnbFin_dense`).

**Budgets are clopen.** Using locality (`gcLocal`: a run of cost `j` reads
its input only to depth `2j` beyond the depth of the answer it gives), a run
of a program `T` on a point is defined on one approximation: `gnbRunIn T r m x`
says `T` answers `r` within `m` steps on `x.ap (gnbHt r + 2m)`. Any point
close to `x` to that depth gives the same answer at the same cost
(`gnbRunIn_near`), so "answers `r` within `m` steps" is clopen
(`gnbRunIn_clopen`); it is monotone in `m` (`gnbRunIn.mono`), two answers on
the same point agree (`gnbRunIn_det`), and on a finite tree it is the old
notion (`gnbRunIn_fin`; for the checker, `gnbAccIn_fin`: exactly `glAcc`).
So "accepted at some budget" is open (`gnbAccepted_open`), and so is
"rejected at some budget". For derivability, a presentation may itself be an
infinite tree: `gnbDerivPt J p` says some finite derivation of `J` is accepted
at some budget with the presentation `p`. It is open in `p`
(`gnbDerivPt_open`), and on finite presentations it is `Derivable`
(`gnbDerivPt_fin`).

**The verdicts.** For a set `S` of points (a claim) and a point `x`: Proved is
the interior of `S` at `x`, Refuted the interior of the complement (the
exterior), Open the boundary, and every point gets exactly one verdict
(`gnbVerdict`). For the claim "accepted", whose points are inputs to the
checker: an accepted input is Proved (`gnbAccepted_int`), a rejected one
Refuted (`gnbRejected_ext`), and a finite input is never Open
(`gnbFin_not_bd`, for every open claim). The boundary is not empty. Let
`gnbInf` be the infinite derivation of `⊢ e = e : M` in monoids by
transitivity forever, `e = e` because `e = e` (by reflexivity) and `e = e`
(by the same again). Each finite cut of it ending in a reflexivity is accepted
(`gnbGood_acc`), and these are arbitrarily close to it (`gnbInf_near`); the
point itself is never accepted (`gnbInf_not_acc`) and never rejected, at any
budget (`gnbInf_not_rej`), so its verdict is Open (`gnbInf_bd`), and it is
not a finite tree (`gnbInf_infinite`). So "accepted" is open and not closed
(`gnbAccepted_not_closed`), where each "accepted within `m`" is clopen. A
finite code with the wrong kind of derivation is Refuted (`gnbBad_ext`), a
finite cut Proved (`gnbGood_int`). Read for one claim `(P, J)`, the points
with that presentation and judgement are its possible certificates: Proved
means a finite certificate is accepted, Refuted that a finite part of the
input already rules acceptance out nearby, Open a certificate that looks
valid to every finite depth and is never finished, as `gnbInf` is.

**`Π₁` claims.** A claim "every challenge passes", an intersection of clopen
challenges, is closed (`gnbClosed_inter`). For the challenges "the `i`-th
entry of the right spine is `tt`" (`gnbPass`, clopen: `gnbPass_clopen`) the
claim `gnbAllPass` is closed; on the points that are streams of challenge
results (`gnbStream s`, entry `i` is `tt` or `ff` as `s i` is), where the
only finite observations are finitely many results, it is never Proved
(`gnbStream_not_int`: every neighbourhood contains a stream with a later
failure), Refuted exactly when some challenge fails (`gnbStream_ext_iff`), and
Open exactly when all pass (`gnbStream_bd`).

* `gnbAgree_symm`, `gnbAgree_trans`, `gnbHt`, **`gnbAgree_eq`** (agreement to the height is equality)
* **`gnbPt`**, `gnbPt.coh_add`, `gnbPt.coh_le`, **`gnbNear`**, `gnbNear.refl`, `gnbNear.symm`,
  `gnbNear.trans`, `gnbNear.mono`, `gnbEquiv`
* `gnbOpen`, `gnbClosed`, `gnbClopen`, `gnbOpen_true`, `gnbOpen_false`, `gnbOpen_inter`,
  `gnbOpen_union`, **`gnbClosed_inter`**, `gnbOpen_sat`
* `gnbInt`, `gnbExt`, `gnbBd`, `gnbInt_sub`, `gnbExt_sub`, **`gnbVerdict`**, `gnbBd_of`
* `gnbFin`, `gnbFin_dense`, **`gnbFin_isolated`**, **`gnbFin_not_bd`**
* `gnbPlug`, `gnbPlug_near`, `gnbDp`, **`gnbRunIn`**, `gnbRun_agree`, `gnbRunIn_at`,
  `gnbRunIn_near`, **`gnbRunIn_clopen`**, `gnbRunIn.mono`, `gnbRunIn_det`, `gnbRunIn_fin`,
  `gnbRuns`, `gnbRuns_open`
* `gnbAccIn`, **`gnbAccIn_clopen`**, **`gnbAccIn_fin`** (`gnbAccIn m (gnbFin a) ↔ glAcc m a`),
  `gnbAccepted`, `gnbRejected`, **`gnbAccepted_open`**, `gnbRejected_open`, `gnbAccepted_int`,
  **`gnbRejected_ext`**
* `gnbDerivPt`, **`gnbDerivPt_open`**, **`gnbDerivPt_fin`** (`gnbDerivPt J (gnbFin (gtPres P)) ↔ Derivable P J`)
* `gnbDe`, `gnbClaim`, `gnbLink`, `gnbChain`, `gnbChain_check`, `gnbChain_agree`, **`gnbInf`**,
  `gnbGood`, `gnbGood_acc`, `gnbInf_near`, `gnbInf_not_acc`, **`gnbInf_not_rej`**,
  **`gnbInf_bd`**, `gnbAccepted_not_closed`, `gnbInf_infinite`, `gnbBad_ext`, `gnbGood_int`
* `gnbRes`, `gnbComb`, `gnbStream`, `gnbEntry`, `gnbPass`, **`gnbPass_clopen`**, `gnbAllPass`,
  **`gnbAllPass_closed`**, `gnbPass_stream`, `gnbStream_not_int`, **`gnbStream_ext_iff`**,
  **`gnbStream_bd`**

Not proved here. The topology is given by its neighbourhoods; no topology
library is used, and the points are sequences of approximations, not a
quotient (equal points are those close to every depth, `gnbEquiv`; every open
set respects that). The run on an infinite tree is read off one approximation,
chosen by the budget; that this is the only sensible choice is what
`gnbRunIn_near` says, but no evaluation of infinite trees is defined. That
`gnbAllPass` has empty interior is shown at the stream points only, not at
every point of the space (at a non-stream point the claim's neighbourhoods are
not analysed). The boundary example uses an infinite derivation; an infinite
presentation on the boundary of a derivability claim (an open-world theory
that never refutes) is not constructed, though `gnbDerivPt_open` is the
setting for it.
-/
import TreeCalculus.GatCost

namespace TreeCalculus
namespace Gat
open Examples

/-! ## Agreement to a depth is an equivalence; agreement to the height is equality -/

theorem gnbAgree_symm {n : Nat} {a b : Tree} (h : Tree.gcAgree n a b) : Tree.gcAgree n b a := by
  induction h with
  | zero a b => exact .zero b a
  | leaf n => exact .leaf n
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2

theorem gnbAgree_trans {n : Nat} {a b c : Tree} (h1 : Tree.gcAgree n a b)
    (h2 : Tree.gcAgree n b c) : Tree.gcAgree n a c := by
  induction h1 generalizing c with
  | zero a b => exact .zero a c
  | leaf n =>
    have e := Tree.gcAgree_leaf_inv h2
    subst e
    exact .leaf n
  | stem _ ih =>
    obtain ⟨c', rfl, h⟩ := Tree.gcAgree_stem_inv h2
    exact .stem (ih h)
  | fork _ _ ih1 ih2 =>
    obtain ⟨c1, c2, rfl, ha, hb⟩ := Tree.gcAgree_fork_inv h2
    exact .fork (ih1 ha) (ih2 hb)

/-- The height of a finite tree (the root at depth 1). -/
def gnbHt : Tree → Nat
  | .leaf => 1
  | .stem t => gnbHt t + 1
  | .fork a b => max (gnbHt a) (gnbHt b) + 1

/-- **Agreement to the height of a tree is equality.** -/
theorem gnbAgree_eq : ∀ {t u : Tree} {n : Nat}, gnbHt t ≤ n → Tree.gcAgree n t u → t = u
  | .leaf, _, 0, hn, _ => by simp only [gnbHt] at hn; omega
  | .leaf, _, _ + 1, _, h => (Tree.gcAgree_leaf_inv h).symm
  | .stem _, _, 0, hn, _ => by simp only [gnbHt] at hn; omega
  | .stem t, _, n + 1, hn, h => by
    obtain ⟨u', rfl, h'⟩ := Tree.gcAgree_stem_inv h
    have : gnbHt t ≤ n := by simp only [gnbHt] at hn; omega
    rw [gnbAgree_eq this h']
  | .fork _ _, _, 0, hn, _ => by simp only [gnbHt] at hn; omega
  | .fork a b, _, n + 1, hn, h => by
    obtain ⟨c, d, rfl, h1, h2⟩ := Tree.gcAgree_fork_inv h
    simp only [gnbHt] at hn
    have ha : gnbHt a ≤ n := by have := Nat.le_max_left (gnbHt a) (gnbHt b); omega
    have hb : gnbHt b ≤ n := by have := Nat.le_max_right (gnbHt a) (gnbHt b); omega
    rw [gnbAgree_eq ha h1, gnbAgree_eq hb h2]

/-! ## Possibly infinite trees, and the depth topology -/

/-- **A possibly infinite tree**, as a coherent sequence of finite
approximations: the `n`-th is correct to depth `n`. -/
structure gnbPt where
  ap : Nat → Tree
  coh : ∀ n, Tree.gcAgree n (ap n) (ap (n + 1))

theorem gnbPt.coh_add (x : gnbPt) (n : Nat) : ∀ k, Tree.gcAgree n (x.ap n) (x.ap (n + k))
  | 0 => Tree.gcAgree.refl n _
  | k + 1 => gnbAgree_trans (x.coh_add n k) (Tree.gcAgree.mono (x.coh (n + k)) (by omega))

theorem gnbPt.coh_le (x : gnbPt) {n m : Nat} (h : n ≤ m) : Tree.gcAgree n (x.ap n) (x.ap m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact x.coh_add n k

/-- **Close to depth `n`**: the `n`-th approximations agree to depth `n`. -/
def gnbNear (n : Nat) (x y : gnbPt) : Prop := Tree.gcAgree n (x.ap n) (y.ap n)

theorem gnbNear.refl (n : Nat) (x : gnbPt) : gnbNear n x x := Tree.gcAgree.refl n (x.ap n)

theorem gnbNear.symm {n : Nat} {x y : gnbPt} (h : gnbNear n x y) : gnbNear n y x :=
  gnbAgree_symm h

theorem gnbNear.trans {n : Nat} {x y z : gnbPt} (h1 : gnbNear n x y) (h2 : gnbNear n y z) :
    gnbNear n x z :=
  gnbAgree_trans h1 h2

theorem gnbNear.mono {n n' : Nat} {x y : gnbPt} (h : gnbNear n' x y) (hn : n ≤ n') :
    gnbNear n x y :=
  gnbAgree_trans (x.coh_le hn)
    (gnbAgree_trans (Tree.gcAgree.mono (show Tree.gcAgree n' (x.ap n') (y.ap n') from h) hn)
      (gnbAgree_symm (y.coh_le hn)))

/-- Two points are equal as infinite trees when close to every depth. -/
def gnbEquiv (x y : gnbPt) : Prop := ∀ n, gnbNear n x y

/-- **Open sets** of the depth topology. -/
def gnbOpen (S : gnbPt → Prop) : Prop := ∀ x, S x → ∃ n, ∀ y, gnbNear n x y → S y

def gnbClosed (S : gnbPt → Prop) : Prop := gnbOpen fun x => ¬ S x

def gnbClopen (S : gnbPt → Prop) : Prop := gnbOpen S ∧ gnbClosed S

theorem gnbOpen_true : gnbOpen fun _ => True := fun _ _ => ⟨0, fun _ _ => trivial⟩

theorem gnbOpen_false : gnbOpen fun _ => False := fun _ h => h.elim

theorem gnbOpen_inter {S T : gnbPt → Prop} (h1 : gnbOpen S) (h2 : gnbOpen T) :
    gnbOpen fun x => S x ∧ T x := by
  rintro x ⟨a, b⟩
  obtain ⟨n1, h1'⟩ := h1 x a
  obtain ⟨n2, h2'⟩ := h2 x b
  exact ⟨max n1 n2, fun y hy =>
    ⟨h1' y (hy.mono (Nat.le_max_left _ _)), h2' y (hy.mono (Nat.le_max_right _ _))⟩⟩

theorem gnbOpen_union {ι : Type} {S : ι → gnbPt → Prop} (h : ∀ i, gnbOpen (S i)) :
    gnbOpen fun x => ∃ i, S i x := by
  rintro x ⟨i, hi⟩
  obtain ⟨n, hn⟩ := h i x hi
  exact ⟨n, fun y hy => ⟨i, hn y hy⟩⟩

/-- **An intersection of closed sets is closed**: a claim "every challenge
passes" is closed when each challenge is. -/
theorem gnbClosed_inter {ι : Type} {S : ι → gnbPt → Prop} (h : ∀ i, gnbClosed (S i)) :
    gnbClosed fun x => ∀ i, S i x := by
  intro x hx
  obtain ⟨i, hi⟩ := Classical.not_forall.1 hx
  obtain ⟨n, hn⟩ := h i x hi
  exact ⟨n, fun y hy hall => hn y hy (hall i)⟩

/-- Open sets respect equality of infinite trees. -/
theorem gnbOpen_sat {S : gnbPt → Prop} (h : gnbOpen S) {x y : gnbPt} (hx : S x)
    (he : gnbEquiv x y) : S y :=
  let ⟨n, hn⟩ := h x hx
  hn y (he n)

/-! ## Interior, exterior, boundary: the three verdicts -/

/-- **Proved**: a neighbourhood of `x` lies in `S`. -/
def gnbInt (S : gnbPt → Prop) (x : gnbPt) : Prop := ∃ n, ∀ y, gnbNear n x y → S y

/-- **Refuted**: a neighbourhood of `x` misses `S`. -/
def gnbExt (S : gnbPt → Prop) (x : gnbPt) : Prop := gnbInt (fun y => ¬ S y) x

/-- **Open**: neither. -/
def gnbBd (S : gnbPt → Prop) (x : gnbPt) : Prop := ¬ gnbInt S x ∧ ¬ gnbExt S x

theorem gnbInt_sub {S : gnbPt → Prop} {x : gnbPt} (h : gnbInt S x) : S x :=
  let ⟨n, hn⟩ := h
  hn x (gnbNear.refl n x)

theorem gnbExt_sub {S : gnbPt → Prop} {x : gnbPt} (h : gnbExt S x) : ¬ S x := gnbInt_sub h

/-- **Every point gets exactly one verdict.** -/
theorem gnbVerdict (S : gnbPt → Prop) (x : gnbPt) :
    (gnbInt S x ∨ gnbExt S x ∨ gnbBd S x) ∧ ¬ (gnbInt S x ∧ gnbExt S x) := by
  refine ⟨?_, fun ⟨h1, h2⟩ => gnbExt_sub h2 (gnbInt_sub h1)⟩
  rcases Classical.em (gnbInt S x) with h1 | h1
  · exact .inl h1
  · rcases Classical.em (gnbExt S x) with h2 | h2
    · exact .inr (.inl h2)
    · exact .inr (.inr ⟨h1, h2⟩)

/-- A point outside `S` with points of `S` arbitrarily close is on the
boundary. -/
theorem gnbBd_of {S : gnbPt → Prop} {x : gnbPt} (hx : ¬ S x)
    (hd : ∀ n, ∃ y, gnbNear n x y ∧ S y) : gnbBd S x :=
  ⟨fun h => hx (gnbInt_sub h), fun ⟨n, hn⟩ => let ⟨y, hy, hS⟩ := hd n; hn y hy hS⟩

/-! ## Finite trees: isolated and dense -/

/-- A finite tree as a point. -/
def gnbFin (t : Tree) : gnbPt := ⟨fun _ => t, fun n => Tree.gcAgree.refl n t⟩

/-- Every point is a limit of finite trees: its own approximations. -/
theorem gnbFin_dense (x : gnbPt) (n : Nat) : gnbNear n x (gnbFin (x.ap n)) :=
  Tree.gcAgree.refl n (x.ap n)

/-- **A finite tree's equivalence class is isolated**: whatever is close to it
to its height is equivalent to it (`gnbEquiv`), though not equal as a raw
sequence. -/
theorem gnbFin_isolated (t : Tree) (y : gnbPt) (h : gnbNear (gnbHt t) (gnbFin t) y) :
    gnbEquiv (gnbFin t) y := by
  have h' : Tree.gcAgree (gnbHt t) t (y.ap (gnbHt t)) := h
  have e : t = y.ap (gnbHt t) := gnbAgree_eq (Nat.le_refl _) h'
  intro n
  rcases Nat.le_total n (gnbHt t) with hn | hn
  · exact h.mono hn
  · have h2 := y.coh_le hn
    rw [← e] at h2
    have e2 : t = y.ap n := gnbAgree_eq (Nat.le_refl _) h2
    show Tree.gcAgree n t (y.ap n)
    rw [← e2]
    exact Tree.gcAgree.refl n t

/-- **On finite trees no verdict is Open**: a finite point is never on the
boundary of an open claim. -/
theorem gnbFin_not_bd {S : gnbPt → Prop} (hS : gnbOpen S) (t : Tree) : ¬ gnbBd S (gnbFin t) := by
  rintro ⟨hi, he⟩
  rcases Classical.em (S (gnbFin t)) with hs | hs
  · exact hi (hS _ hs)
  · apply he
    refine ⟨gnbHt t, fun y hy hSy => hs ?_⟩
    exact gnbOpen_sat hS hSy (fun n => gnbNear.symm (gnbFin_isolated t y hy n))

/-- Putting a point in the left slot of a fork with a fixed right side. -/
def gnbPlug (c : Tree) (p : gnbPt) : gnbPt :=
  ⟨fun n => .fork (p.ap n) c,
   fun n => Tree.gcAgree.mono (Tree.gcAgree.fork_l (b := c) (p.coh n)) (Nat.le_succ n)⟩

theorem gnbPlug_near {c : Tree} {n : Nat} {p q : gnbPt} (h : gnbNear n p q) :
    gnbNear n (gnbPlug c p) (gnbPlug c q) :=
  Tree.gcAgree.mono (Tree.gcAgree.fork_l (b := c) h) (Nat.le_succ n)

/-! ## Runs on possibly infinite trees -/

/-- The depth of approximation read by a run answering `r` within `m` steps. -/
def gnbDp (r : Tree) (m : Nat) : Nat := gnbHt r + 2 * m

/-- **`T` answers `r` within `m` steps on `x`**, read on the approximation of
depth `gnbHt r + 2m`. -/
def gnbRunIn (T r : Tree) (m : Nat) (x : gnbPt) : Prop :=
  ∃ j, j ≤ m ∧ Tree.EvalC T (x.ap (gnbDp r m)) r j

/-- Locality with the answer kept: a run of cost `j` answering `r` gives the
same answer at the same cost on every input agreeing to depth
`gnbHt r + 2j`. -/
theorem gnbRun_agree {T a b r : Tree} {j : Nat} (h : Tree.EvalC T a r j)
    (hab : Tree.gcAgree (gnbHt r + 2 * j) a b) : Tree.EvalC T b r j := by
  obtain ⟨r', e, hr⟩ := Tree.gcLocal h (gnbHt r) T b (Tree.gcAgree.refl _ _) hab
  rw [gnbAgree_eq (Nat.le_refl _) hr]
  exact e

theorem gnbRunIn_at {T r : Tree} {m : Nat} {x : gnbPt} (h : gnbRunIn T r m x) {n : Nat}
    (hn : gnbDp r m ≤ n) : ∃ j, j ≤ m ∧ Tree.EvalC T (x.ap n) r j := by
  obtain ⟨j, hj, e⟩ := h
  exact ⟨j, hj, gnbRun_agree e (Tree.gcAgree.mono (x.coh_le hn)
    (by show gnbHt r + 2 * j ≤ gnbHt r + 2 * m; omega))⟩

/-- **A budgeted answer is stable**: every point close enough gives it. -/
theorem gnbRunIn_near {T r : Tree} {m : Nat} {x y : gnbPt} (h : gnbRunIn T r m x)
    (hn : gnbNear (gnbDp r m) x y) : gnbRunIn T r m y := by
  obtain ⟨j, hj, e⟩ := h
  exact ⟨j, hj, gnbRun_agree e (Tree.gcAgree.mono hn
    (by show gnbHt r + 2 * j ≤ gnbHt r + 2 * m; omega))⟩

/-- **"Answers `r` within `m` steps" is clopen.** -/
theorem gnbRunIn_clopen (T r : Tree) (m : Nat) : gnbClopen (gnbRunIn T r m) :=
  ⟨fun _ hx => ⟨gnbDp r m, fun _ hy => gnbRunIn_near hx hy⟩,
   fun _ hx => ⟨gnbDp r m, fun _ hy hry => hx (gnbRunIn_near hry (gnbNear.symm hy))⟩⟩

theorem gnbRunIn.mono {T r : Tree} {m m' : Nat} {x : gnbPt} (h : gnbRunIn T r m x)
    (hm : m ≤ m') : gnbRunIn T r m' x := by
  obtain ⟨j, hj, e⟩ := gnbRunIn_at h (n := gnbDp r m')
    (by show gnbHt r + 2 * m ≤ gnbHt r + 2 * m'; omega)
  exact ⟨j, by omega, e⟩

/-- Two answers on the same point are the same answer. -/
theorem gnbRunIn_det {T r1 r2 : Tree} {m1 m2 : Nat} {x : gnbPt} (h1 : gnbRunIn T r1 m1 x)
    (h2 : gnbRunIn T r2 m2 x) : r1 = r2 := by
  obtain ⟨j1, -, e1⟩ := gnbRunIn_at h1 (n := gnbDp r1 m1 + gnbDp r2 m2) (by omega)
  obtain ⟨j2, -, e2⟩ := gnbRunIn_at h2 (n := gnbDp r1 m1 + gnbDp r2 m2) (by omega)
  exact (e1.det e2).1

theorem gnbRunIn_fin {T r t : Tree} {m : Nat} :
    gnbRunIn T r m (gnbFin t) ↔ ∃ j, j ≤ m ∧ Tree.EvalC T t r j := Iff.rfl

/-- `T` answers `r` at some budget. -/
def gnbRuns (T r : Tree) (x : gnbPt) : Prop := ∃ m, gnbRunIn T r m x

theorem gnbRuns_open (T r : Tree) : gnbOpen (gnbRuns T r) :=
  gnbOpen_union (S := fun m => gnbRunIn T r m) fun m => (gnbRunIn_clopen T r m).1

/-! ## The checker -/

/-- The checker accepts within `m` steps. -/
def gnbAccIn (m : Nat) (x : gnbPt) : Prop := gnbRunIn gxCheckT Tree.tt m x

/-- The checker accepts at some budget. -/
def gnbAccepted (x : gnbPt) : Prop := gnbRuns gxCheckT Tree.tt x

/-- The checker rejects at some budget. -/
def gnbRejected (x : gnbPt) : Prop := gnbRuns gxCheckT Tree.ff x

/-- **"Accepted within `m` steps" is clopen.** -/
theorem gnbAccIn_clopen (m : Nat) : gnbClopen (gnbAccIn m) := gnbRunIn_clopen _ _ m

/-- On a finite tree it is `glAcc`, the budgeted acceptance of `GatRefl`. -/
theorem gnbAccIn_fin {m : Nat} {a : Tree} : gnbAccIn m (gnbFin a) ↔ glAcc m a := Iff.rfl

/-- **"Accepted at some budget" is open.** -/
theorem gnbAccepted_open : gnbOpen gnbAccepted := gnbRuns_open _ _

theorem gnbRejected_open : gnbOpen gnbRejected := gnbRuns_open _ _

/-- An accepted input is Proved. -/
theorem gnbAccepted_int {x : gnbPt} (h : gnbAccepted x) : gnbInt gnbAccepted x :=
  gnbAccepted_open x h

/-- **A rejected input is Refuted**: a neighbourhood of it is rejected, hence
never accepted. -/
theorem gnbRejected_ext {x : gnbPt} (h : gnbRejected x) : gnbExt gnbAccepted x := by
  obtain ⟨n, hn⟩ := gnbRejected_open x h
  refine ⟨n, fun y hy hacc => ?_⟩
  obtain ⟨m, hm⟩ := hacc
  obtain ⟨m', hm'⟩ := hn y hy
  exact absurd (gnbRunIn_det hm hm') (by decide)

/-- **Derivability over a possibly infinite presentation**: some finite
derivation of `J` is accepted at some budget, with presentation `p`. -/
def gnbDerivPt (J : Judgement) (p : gnbPt) : Prop :=
  ∃ d, gnbAccepted (gnbPlug (.fork (gtJ J) (gtDeriv d)) p)

/-- **Derivability is open in the presentation.** -/
theorem gnbDerivPt_open (J : Judgement) : gnbOpen (gnbDerivPt J) := by
  rintro p ⟨d, hd⟩
  obtain ⟨n, hn⟩ := gnbAccepted_open _ hd
  exact ⟨n, fun q hq => ⟨d, hn _ (gnbPlug_near hq)⟩⟩

/-- **On finite presentations it is derivability.** -/
theorem gnbDerivPt_fin {P : Pres} {J : Judgement} :
    gnbDerivPt J (gnbFin (gtPres P)) ↔ Derivable P J := by
  rw [derivable_iff_glProv]
  constructor
  · rintro ⟨d, m, hm⟩
    exact ⟨m, d, hm⟩
  · rintro ⟨m, d, hm⟩
    exact ⟨d, m, hm⟩

/-! ## A point on the boundary: transitivity forever -/

/-- `⊢ e : M` in monoids. -/
def gnbDe : Deriv := .op (.argsNil .teleNil)

/-- The claim `⊢ e = e : M`. -/
def gnbClaim : Judgement := .tmEq [] Mon.e Mon.e Mon.M

/-- One link: `e = e` by transitivity through `e`, the first half by
reflexivity, the second half `r`. -/
def gnbLink (r : Deriv) : Deriv := .trans Mon.e (.refl gnbDe) r

/-- `n` links, then `z`. -/
def gnbChain : Nat → Deriv → Deriv
  | 0, z => z
  | n + 1, z => gnbLink (gnbChain n z)

theorem gnbRefl_check : check Mon.pres gnbClaim (.refl gnbDe) = true := by decide +kernel

theorem gnbLink_check (r : Deriv) :
    check Mon.pres gnbClaim (gnbLink r) = check Mon.pres gnbClaim r := by
  have h : check Mon.pres gnbClaim (gnbLink r) =
      (check Mon.pres gnbClaim (.refl gnbDe) && check Mon.pres gnbClaim r) := rfl
  rw [h, gnbRefl_check, Bool.true_and]

/-- A chain is accepted exactly when its end is. -/
theorem gnbChain_check : ∀ (n : Nat) (z : Deriv),
    check Mon.pres gnbClaim (gnbChain n z) = check Mon.pres gnbClaim z
  | 0, _ => rfl
  | n + 1, z => (gnbLink_check _).trans (gnbChain_check n z)

theorem gnbChain_succ : ∀ (n : Nat) (z : Deriv), gnbChain (n + 1) z = gnbChain n (gnbLink z)
  | 0, _ => rfl
  | n + 1, z => congrArg gnbLink (gnbChain_succ n z)

/-- Two chains of `n` links agree to depth `3n`, whatever their ends. -/
theorem gnbChain_agree : ∀ (n : Nat) (z z' : Deriv),
    Tree.gcAgree (3 * n) (gtDeriv (gnbChain n z)) (gtDeriv (gnbChain n z'))
  | 0, _, _ => .zero _ _
  | n + 1, z, z' => by
    have ih := gnbChain_agree n z z'
    exact (Tree.gcAgree.fork_r (a := Tree.num 8) (Tree.gcAgree.fork_r (a := gtTm Mon.e)
      (Tree.gcAgree.fork_r (a := gtDeriv (.refl gnbDe)) ih))).cast (by omega)

theorem gnbEnc_agree (n : Nat) (z z' : Deriv) :
    Tree.gcAgree n (gtEnc Mon.pres gnbClaim (gnbChain n z)) (gtEnc Mon.pres gnbClaim (gnbChain n z')) :=
  Tree.gcAgree.mono (Tree.gcAgree.fork_r (a := gtPres Mon.pres)
    (Tree.gcAgree.fork_r (a := gtJ gnbClaim) (gnbChain_agree n z z'))) (by omega)

/-- **The infinite derivation** `e = e` by transitivity forever: its `n`-th
approximation is `n` links ending in a derivation of nothing (`teleNil`). -/
def gnbInf : gnbPt where
  ap n := gtEnc Mon.pres gnbClaim (gnbChain n .teleNil)
  coh n := by
    show Tree.gcAgree n (gtEnc Mon.pres gnbClaim (gnbChain n .teleNil))
      (gtEnc Mon.pres gnbClaim (gnbChain (n + 1) .teleNil))
    rw [gnbChain_succ]
    exact gnbEnc_agree n _ _

/-- The finite cut: `n` links ending in reflexivity. -/
def gnbGood (n : Nat) : Tree := gtEnc Mon.pres gnbClaim (gnbChain n (.refl gnbDe))

theorem gnbGood_check (n : Nat) : check Mon.pres gnbClaim (gnbChain n (.refl gnbDe)) = true :=
  (gnbChain_check n _).trans gnbRefl_check

theorem gnbGood_acc (n : Nat) : gnbAccepted (gnbFin (gnbGood n)) := by
  obtain ⟨j, hj⟩ := (gxCheckT_tt.2 (gnbGood_check n)).cost
  exact ⟨j, j, Nat.le_refl _, hj⟩

theorem gnbInf_near (n : Nat) : gnbNear n gnbInf (gnbFin (gnbGood n)) := gnbEnc_agree n _ _

/-- The infinite derivation is never accepted. -/
theorem gnbInf_not_acc : ¬ gnbAccepted gnbInf := by
  rintro ⟨m, j, -, hj⟩
  have := (gxCheckT_tt (P := Mon.pres) (J := gnbClaim)
    (d := gnbChain (gnbDp Tree.tt m) .teleNil)).1 hj.eval
  rw [gnbChain_check] at this
  exact absurd this (by decide +kernel)

/-- **The infinite derivation is never rejected either, at any budget**: a run
short enough to reject it cannot tell it from a finite cut, which is
accepted. -/
theorem gnbInf_not_rej : ¬ gnbRejected gnbInf := by
  rintro ⟨m, j, hj, e⟩
  have hag : Tree.gcAgree (gnbHt Tree.ff + 2 * j) (gnbInf.ap (gnbDp Tree.ff m))
      (gnbGood (gnbDp Tree.ff m)) :=
    Tree.gcAgree.mono (gnbEnc_agree _ _ _)
      (by show gnbHt Tree.ff + 2 * j ≤ gnbHt Tree.ff + 2 * m; omega)
  have e' := gnbRun_agree e hag
  have := (gxCheckT_spec Mon.pres gnbClaim (gnbChain (gnbDp Tree.ff m) (.refl gnbDe)) _).1 e'.eval
  rw [gnbGood_check] at this
  exact absurd this (by decide +kernel)

/-- **Its verdict is Open**: on the boundary of "accepted". -/
theorem gnbInf_bd : gnbBd gnbAccepted gnbInf :=
  gnbBd_of gnbInf_not_acc fun n => ⟨_, gnbInf_near n, gnbGood_acc n⟩

/-- **"Accepted at some budget" is open but not closed**: its complement
contains `gnbInf` and no neighbourhood of it. -/
theorem gnbAccepted_not_closed : ¬ gnbClosed gnbAccepted := fun h =>
  let ⟨n, hn⟩ := h gnbInf gnbInf_not_acc
  hn _ (gnbInf_near n) (gnbGood_acc n)

/-- It is not a finite tree. -/
theorem gnbInf_infinite (t : Tree) : ¬ gnbEquiv gnbInf (gnbFin t) := by
  intro he
  have h1 : gnbNear (gnbHt t) (gnbFin t) (gnbFin (gnbGood (gnbHt t))) :=
    gnbNear.trans (gnbNear.symm (he _)) (gnbInf_near _)
  have h2 := gnbFin_isolated t _ h1
  have hacc : gnbAccepted (gnbFin t) :=
    gnbOpen_sat gnbAccepted_open (gnbGood_acc _) fun n => gnbNear.symm (h2 n)
  exact gnbInf_not_acc (gnbOpen_sat gnbAccepted_open hacc fun n => gnbNear.symm (he n))

/-- A finite code whose derivation derives nothing of that form. -/
def gnbBad : Tree := gtEnc Mon.pres gnbClaim .teleNil

/-- It is Refuted. -/
theorem gnbBad_ext : gnbExt gnbAccepted (gnbFin gnbBad) := by
  apply gnbRejected_ext
  obtain ⟨j, hj⟩ := (gxCheckT_ff.2 (by decide +kernel :
    check Mon.pres gnbClaim .teleNil = false)).cost
  exact ⟨j, j, Nat.le_refl _, hj⟩

/-- A finite cut is Proved. -/
theorem gnbGood_int (n : Nat) : gnbInt gnbAccepted (gnbFin (gnbGood n)) :=
  gnbAccepted_int (gnbGood_acc n)

/-! ## A `Π₁` claim: every challenge passes -/

def gnbRes (b : Bool) : Tree := if b then Tree.tt else Tree.ff

/-- The first `n` results of the stream `s`, as a right comb. -/
def gnbComb : Nat → (Nat → Bool) → Tree
  | 0, _ => .leaf
  | n + 1, s => .fork (gnbRes (s 0)) (gnbComb n fun i => s (i + 1))

theorem gnbComb_coh : ∀ (n : Nat) (s : Nat → Bool), Tree.gcAgree n (gnbComb n s) (gnbComb (n + 1) s)
  | 0, _ => .zero _ _
  | n + 1, _ => .fork (Tree.gcAgree.refl n _) (gnbComb_coh n _)

/-- **A stream of challenge results** as an infinite tree. -/
def gnbStream (s : Nat → Bool) : gnbPt := ⟨fun n => gnbComb n s, fun n => gnbComb_coh n s⟩

/-- The `i`-th entry of the right spine. -/
def gnbEntry : Nat → Tree → Option Tree
  | 0, .fork a _ => some a
  | i + 1, .fork _ b => gnbEntry i b
  | _, _ => none

/-- **Challenge `i` passes**: the `i`-th entry is `tt`. -/
def gnbPass (i : Nat) (x : gnbPt) : Prop := gnbEntry i (x.ap (i + 3)) = some Tree.tt

theorem gnbEntry_agree : ∀ (i : Nat) (a b : Tree), Tree.gcAgree (i + 3) a b →
    gnbEntry i a = some Tree.tt → gnbEntry i b = some Tree.tt
  | 0, a, b, h, he => by
    cases a with
    | fork a1 a2 =>
      simp only [gnbEntry, Option.some.injEq] at he
      subst he
      obtain ⟨c, d, rfl, h1, -⟩ := Tree.gcAgree_fork_inv (h.cast (by omega : 0 + 3 = 2 + 1))
      have e : Tree.tt = c := gnbAgree_eq (by decide) h1
      rw [← e]
      rfl
    | leaf => simp [gnbEntry] at he
    | stem _ => simp [gnbEntry] at he
  | i + 1, a, b, h, he => by
    cases a with
    | fork a1 a2 =>
      obtain ⟨c, d, rfl, -, h2⟩ := Tree.gcAgree_fork_inv (h.cast (by omega : i + 1 + 3 = (i + 3) + 1))
      exact gnbEntry_agree i a2 d h2 he
    | leaf => simp [gnbEntry] at he
    | stem _ => simp [gnbEntry] at he

/-- **Each challenge is clopen**: its result is a finite observation. -/
theorem gnbPass_clopen (i : Nat) : gnbClopen (gnbPass i) :=
  ⟨fun _ hx => ⟨i + 3, fun _ hy => gnbEntry_agree i _ _ hy hx⟩,
   fun _ hx => ⟨i + 3, fun _ hy hpy => hx (gnbEntry_agree i _ _ (gnbNear.symm hy) hpy)⟩⟩

/-- **Every challenge passes.** -/
def gnbAllPass (x : gnbPt) : Prop := ∀ i, gnbPass i x

/-- **The `Π₁` claim is closed.** -/
theorem gnbAllPass_closed : gnbClosed gnbAllPass :=
  gnbClosed_inter fun i => (gnbPass_clopen i).2

theorem gnbEntry_comb : ∀ (i n : Nat) (s : Nat → Bool), i < n →
    gnbEntry i (gnbComb n s) = some (gnbRes (s i))
  | 0, _ + 1, _, _ => rfl
  | i + 1, n + 1, s, h => gnbEntry_comb i n (fun j => s (j + 1)) (by omega)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)

theorem gnbPass_stream (i : Nat) (s : Nat → Bool) : gnbPass i (gnbStream s) ↔ s i = true := by
  show gnbEntry i (gnbComb (i + 3) s) = some Tree.tt ↔ s i = true
  rw [gnbEntry_comb i (i + 3) s (by omega)]
  cases s i <;> decide

theorem gnbComb_congr : ∀ (n : Nat) (s s' : Nat → Bool), (∀ i, i < n → s i = s' i) →
    gnbComb n s = gnbComb n s'
  | 0, _, _, _ => rfl
  | n + 1, s, s', h => by
    show Tree.fork (gnbRes (s 0)) (gnbComb n fun i => s (i + 1)) =
      .fork (gnbRes (s' 0)) (gnbComb n fun i => s' (i + 1))
    rw [h 0 (by omega), gnbComb_congr n _ _ (fun i hi => h (i + 1) (by omega))]

/-- **Finitely many results never settle the claim**: every neighbourhood of a
stream contains a stream that fails a later challenge. -/
theorem gnbStream_fails_near (s : Nat → Bool) (n : Nat) :
    ∃ s', gnbNear n (gnbStream s) (gnbStream s') ∧ ¬ gnbAllPass (gnbStream s') := by
  refine ⟨fun i => if i < n then s i else false, ?_, fun h => ?_⟩
  · show Tree.gcAgree n (gnbComb n s) (gnbComb n fun i => if i < n then s i else false)
    have e : gnbComb n s = gnbComb n (fun i => if i < n then s i else false) :=
      gnbComb_congr n s _ (fun i hi => by simp [hi])
    rw [← e]
    exact Tree.gcAgree.refl n _
  · have h' : (if n < n then s n else false) = true := (gnbPass_stream n _).1 (h n)
    simp at h'

/-- **The claim is never Proved at a stream.** -/
theorem gnbStream_not_int (s : Nat → Bool) : ¬ gnbInt gnbAllPass (gnbStream s) := by
  rintro ⟨n, hn⟩
  obtain ⟨s', hnear, hnot⟩ := gnbStream_fails_near s n
  exact hnot (hn _ hnear)

/-- **It is Refuted exactly when some challenge fails.** -/
theorem gnbStream_ext_iff (s : Nat → Bool) :
    gnbExt gnbAllPass (gnbStream s) ↔ ∃ i, s i = false := by
  constructor
  · intro h
    rcases Classical.em (∃ i, s i = false) with h' | h'
    · exact h'
    · exfalso
      apply gnbExt_sub h
      intro i
      apply (gnbPass_stream i s).2
      cases hs : s i
      · exact absurd ⟨i, hs⟩ h'
      · rfl
  · rintro ⟨i, hi⟩
    refine ⟨i + 3, fun y hy hall => ?_⟩
    have := (gnbPass_stream i s).1 (gnbEntry_agree i _ _ (gnbNear.symm hy) (hall i))
    rw [hi] at this
    exact absurd this (by decide)

/-- **It is Open exactly when every challenge passes.** -/
theorem gnbStream_bd (s : Nat → Bool) : gnbBd gnbAllPass (gnbStream s) ↔ ∀ i, s i = true := by
  constructor
  · intro hb i
    cases hs : s i
    · exact absurd ((gnbStream_ext_iff s).2 ⟨i, hs⟩) hb.2
    · rfl
  · intro h
    refine ⟨gnbStream_not_int s, fun he => ?_⟩
    obtain ⟨i, hi⟩ := (gnbStream_ext_iff s).1 he
    rw [h i] at hi
    exact absurd hi (by decide)

end Gat
end TreeCalculus

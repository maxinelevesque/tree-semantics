import TreeCalculus.GradedLobEssential

/-!
# Copy grades in types, with iteration

`Tree.CopyTyped` bounds the counted copies of a typed program by a constant,
and has no recursion. `Tree.GradedLobEssential` shows that one unfolding of the
affine fixed point `GradedLob.fixA` costs exactly one counted copy in
`Tree.EvalU`, and proves Löb's rule `GradedLob.ulob` with shift one for its
partial-correctness box. This module puts the copy grade into the types and
types a recursion, with a bound on the total counted copies of a run as a
function of the input.

The types are `data k` (a tree carrying `k` units of copy potential per
node), affine functions `A ⊸ B`, and the graded exponential `bang u A` (a
value that may be used `u` times, carrying `u` times the potential of one
use). A closed program of type `data k ⊸ B` with budget `c` makes at most
`c + k · |x|` counted copies on the input `x` (`closed_copies`): the grade `k`
in the type is the price per node of the input. The terms are those of
`Tree.CopyTyped.Tm`, compiled with the affine abstraction
`Tree.CopyIter.compileA`; a variable used `u` times costs one counted copy
per application node of the compiled body that uses it on both sides
(`Tree.Expr.ecopies`), whatever its size.

Recursion is iteration over the stems of a `data` argument, by a fixed point:
`recT s b = GradedLob.fixA F` with `F = λf. △ (△ b (λm'. s (f m'))) (K (K b))`.
The rule `recur` types it at `data k ⊸ B` with budget `cb` when the closed step
`s` has type `B ⊸ B` with budget `cs`, the closed base `b` has type `B` with
budget `cb`, and `cs + 1 ≤ k`. The grade is a total over the run: the fixed
point unfolds `stems x + 1 ≤ |x|` times on `x`, paying one copy each and one run
of the step per stem. It is not a grade per unfolding of an arbitrary fixed
point: such a rule is unsound (`fix_rule_unsound`: the fixed point of the
identity is typed by any per-unfolding rule and has no run), and
`Tree.FixpointCopy` shows that copies per unfolding are not forced in general.

The `+ 1` of the rule is the shift of `GradedLob.ulob`, and it cannot be
dropped: if every run of the step counts at least `q` copies, the iterator
realizes no `data k ⊸ B` with `k ≤ q` (`rec_grade_tight`), because every run
of it counts at least `(q + 1) · stems x + 1` (`rec_copies_ge`, from
`GradedLob.fixA_copies_ge`). For the iterated successor at `data k ⊸ data 0`
the grade `1` is exact (`count_copies`, `count_grade_iff`).

* `Ty`, `Real`, `Sub`, `Real.sub` types, realizability with a copy potential paid in
                                  `Tree.EvalU` counted copies, subtyping
* `copyFree_real`, `pair_real`, `idTr_real`   constants
* `recF`, `recT`, `rec_run`, `rec_real`   **the iterator: one copy per unfolding and `cs`
                                  per run of the step; a realizer of `data k ⊸ B` when
                                  `cs + 1 ≤ k`**
* `rec_fun`, `powF`               it computes `s` applied `stems x` times to `b`
* `rec_copies_ge`, `rec_grade_tight`   **every run counts at least `(q+1) · stems x + 1` if
                                  every run of the step counts at least `q`; so grade
                                  `q + 1` per node is necessary (sufficient too when the
                                  step realizes `B ⊸ B` at potential `q` and the base
                                  realizes `B`, by `rec_real`)**
* `fixA_id_diverges`, `fix_rule_unsound`   **a per-unfolding rule for an arbitrary fixed
                                  point is unsound at every `data k ⊸ B`**
* `Typed`, `Typed.sound`          **the typing judgement and the fundamental lemma**
* `closed_copies`, `const_copies`, `closed_work`   **a typed closed program of type
                                  `data k ⊸ B` and budget `c` runs on every `x` with at most
                                  `c + k |x|` counted copies, so in work at most
                                  `2^(c + k |x|) · (3 (|P| + |x|) + 1)`**
* `countT`, `count_typed`, `count_copies`, `count_grade_iff`   the iterated successor, at
                                  `data 1 ⊸ data 0`: exactly `n + 1` copies on `num n`, the
                                  type's bound; grade `1` is the least
* `dblStep_typed`, `dblT`, `dbl_typed`, `dbl_size`, `dbl_grade_tight`   the doubling
                                  iterator, at `data 2 ⊸ data 0`: at most `2 (n + 1)` and at
                                  least `2 n + 1` copies on `num n`, an answer of size at least
                                  `2^n`; grade `2` is the least
* `twiceTm`, `twice_typed`, `twiceIsFork_typed`, `twiceIsFork_copies`   `λf x. f (f x)`,
                                  untypable in `Tree.CopyTyped`, typed with `f : bang 2 _`
* `examples_spec`                 the three programs run, checked by evaluation

Not proved here. The grades bound counted copies, not cost: `dbl_size` is a
typed program with linearly many copies and an answer of size at least `2^n`
on `num n`, so the bound of `closed_work` on work plus answer size,
exponential in the input, cannot be replaced by a polynomial one on the
strength of copy grades alone. The work of `dblT` alone is linear in `n`; no
typed program with superpolynomial work is exhibited. Volume is not tracked; `Tree.CopyIter` is the volume
discipline, and the two are not combined in one realizability here (a
`bang u` of a function type would need the size of the function in its
potential). The grade of `recur` is an upper bound for this iterator, attained
by `countT` and `dblT`, but not least in general, since the step's budget
`cs` may be inflated; it is not a lower bound for other programs computing the same
function, nor for other fixed points (`Tree.FixpointCopy.X2` pays one copy per
two unfoldings). Iteration is over stems only, with a closed step and a
constant base; the recursion tree is a path, so the comparison with dℓPCF's
forest cardinality (where a body may call itself several times) is argued in
`docs/notes/copy-types.md`, not formalized. `GradedLob.ulob` is not derived from
this system, nor conversely: it is a partial-correctness rule for every
step, while `Typed.sound` is total and only for iteration. Typing is a
relation, not a checker; `CopyIter.CopyFree` constants are a semantic
condition. The model is strict evaluation with uniform routing (`Tree.EvalU`),
which is nondeterministic: upper bounds are for some run, lower bounds for
every run. Amortized potentials and graded exponentials are standard; what is
new is only their use for duplication events in tree calculus, with the
fixed point's copy priced exactly.
-/

namespace TreeCalculus
namespace Tree
namespace CopyGrade
open Expr

/-! ## Types and realizability -/

/-- Types: trees carrying `k` units of copy potential per node, affine
functions, and the graded exponential `bang u A`, a value usable `u` times. -/
inductive Ty where
  | data : Nat → Ty
  | arr : Ty → Ty → Ty
  | bang : Nat → Ty → Ty
  deriving DecidableEq, Repr

/-- `Real A n t`: `t` realizes `A`, and the potential `n` pays for the counted
copies (`Tree.EvalU`) made by using `t` once, together with the potential of
what that use returns. A tree of type `data k` needs `k` per node; a value of
type `bang u A` needs `u` times what one use of it at `A` needs. -/
def Real : Ty → Nat → Tree → Prop
  | .data k, n, t => k * size t ≤ n
  | .arr A B, n, f => ∀ m v, Real A m v →
      ∃ r w c vol m', EvalU f v r w c vol ∧ Real B m' r ∧ c + m' ≤ n + m
  | .bang u A, n, t => ∃ a, Real A a t ∧ u * a ≤ n

theorem Real.mono : ∀ {A : Ty} {n n' : Nat} {t : Tree}, Real A n t → n ≤ n' → Real A n' t
  | .data _, _, _, _, h, hn => Nat.le_trans h hn
  | .arr _ _, _, _, _, h, hn => fun m v hv => by
    obtain ⟨r, w, c, vol, m', hr, hR, hk⟩ := h m v hv
    exact ⟨r, w, c, vol, m', hr, hR, by omega⟩
  | .bang _ _, _, _, _, ⟨a, ha, hu⟩, hn => ⟨a, ha, by omega⟩

/-- Subtyping. `data k` may be used `u` times at `data k'` when `u · k' ≤ k`;
every value may be used once; dereliction for `u ≥ 1`. -/
inductive Sub : Ty → Ty → Prop where
  | data {k k' : Nat} : k' ≤ k → Sub (.data k) (.data k')
  | arr {A A' B B' : Ty} : Sub A' A → Sub B B' → Sub (.arr A B) (.arr A' B')
  | dataBang {k k' u : Nat} : u * k' ≤ k → Sub (.data k) (.bang u (.data k'))
  | one {A : Ty} : Sub A (.bang 1 A)
  | derel {u : Nat} {A : Ty} : 1 ≤ u → Sub (.bang u A) A
  | bang {u u' : Nat} {A A' : Ty} : u' ≤ u → Sub A A' → Sub (.bang u A) (.bang u' A')
  | trans {A B C : Ty} : Sub A B → Sub B C → Sub A C

theorem Sub.refl : ∀ A : Ty, Sub A A
  | .data _ => .data (Nat.le_refl _)
  | .arr A B => .arr (Sub.refl A) (Sub.refl B)
  | .bang _ A => .bang (Nat.le_refl _) (Sub.refl A)

theorem Real.sub {A A' : Ty} (hs : Sub A A') : ∀ {n : Nat} {t : Tree}, Real A n t → Real A' n t := by
  induction hs with
  | data hk =>
    intro n t h
    exact Nat.le_trans (Nat.mul_le_mul_right _ hk) h
  | arr _ _ ih1 ih2 =>
    intro n t h m v hv
    obtain ⟨r, w, c, vol, m', hr, hR, hk⟩ := h m v (ih1 hv)
    exact ⟨r, w, c, vol, m', hr, ih2 hR, hk⟩
  | @dataBang k k' u hk =>
    intro n t h
    refine ⟨k' * size t, Nat.le_refl _, ?_⟩
    have : u * k' * size t ≤ k * size t := Nat.mul_le_mul_right _ hk
    simp only [Real] at h
    rw [← Nat.mul_assoc]
    omega
  | one =>
    intro n t h
    exact ⟨n, h, by omega⟩
  | @derel u A hu =>
    intro n t h
    obtain ⟨a, ha, hle⟩ := h
    exact ha.mono (Nat.le_trans (Nat.le_mul_of_pos_left a hu) hle)
  | @bang u u' A A' hu _ ih =>
    intro n t h
    obtain ⟨a, ha, hle⟩ := h
    exact ⟨a, ih ha, Nat.le_trans (Nat.mul_le_mul_right a hu) hle⟩
  | trans _ _ ih1 ih2 =>
    intro n t h
    exact ih2 (ih1 h)

/-! ## Constants -/

/-- A copy-free tree realizes `data k ⊸ data j` for `j ≤ k`, with potential
`j · |t|`. -/
theorem copyFree_real {t : Tree} (h : CopyIter.CopyFree t) {k j : Nat} (hjk : j ≤ k) :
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

/-- `△` realizes pairing `data k ⊸ data k ⊸ data j` for `j ≤ k`. -/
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

/-- The triage identity realizes `A ⊸ A` with potential zero, at every `A`. -/
theorem idTr_real (A : Ty) : Real (.arr A A) 0 CopyTyped.idTr :=
  fun m v hv => ⟨v, _, 0, 0, m, Expr.idTr_evalU v, hv, by omega⟩

/-! ## Iteration through the affine fixed point

`recT s b` is `GradedLob.fixA F` for the step
`F = λf. △ (△ b (λm'. s (f m'))) (K (K b))`, compiled by `lamA`: on a leaf or a
fork it answers `b`, on `stem m'` it answers `s` applied to its own answer on
`m'`. So on `num n` it answers `s` applied `n` times to `b`. -/

/-- `s (f m')`, with `m'` the newest variable and `f` the next. -/
def recInner (s : Tree) : Expr (Option (Option Empty)) :=
  .app (.const s) (.app (.var (some none)) (.var none))

/-- The body of the step `F`, in the variable `f`. -/
def recBody (s b : Tree) : Expr (Option Empty) :=
  Expr.tri (.const b) (absA (recInner s)) (.const (fork leaf (fork leaf b)))

/-- The step `F = λf. △ (△ b (λm'. s (f m'))) (K (K b))`. -/
def recF (s b : Tree) : Tree := lamA ρ0 (recBody s b)

/-- **The iterator**: the affine fixed point of `recF s b`. -/
def recT (s b : Tree) : Tree := GradedLob.fixA (recF s b)

/-- What `F f` returns: a triage closure. -/
def recG (s b f : Tree) : Tree :=
  fork (fork b (lamA (ext ρ0 f) (recInner s))) (fork leaf (fork leaf b))

theorem ecopies_recBody (s b : Tree) : ecopies (recBody s b) = 0 := by
  simp [recBody, recInner, Expr.tri, absA, ecopies, occ]

theorem ecopies_recInner (s : Tree) : ecopies (recInner s) = 0 := by
  simp [recInner, ecopies, occ]

/-- `F f` builds the triage closure without a counted copy. -/
theorem recF_eval (s b f : Tree) : ∃ n, EvalU (recF s b) f (recG s b f) n 0 0 := by
  obtain ⟨n1, h1⟩ := absA_evU (ext ρ0 f) (recInner s)
  obtain ⟨n2, h2⟩ := tri_evU (EvU.const (ρ := ext ρ0 f) b) h1
    (EvU.const (fork leaf (fork leaf b)))
  have := lamA_evalU (ρ := ρ0) (e := recBody s b) (v := f) h2
  rw [ecopies_recBody] at this
  exact ⟨_, this.cast rfl (by omega) (by omega)⟩

/-- On `stem m'` the closure runs `f` on `m'` and then `s`, with no counted copy
of its own. -/
theorem recG_stem {s b f m' r1 r : Tree} {n1 c1 v1 n2 c2 v2 : Nat}
    (h1 : EvalU f m' r1 n1 c1 v1) (h2 : EvalU s r1 r n2 c2 v2) :
    ∃ n v, EvalU (recG s b f) (stem m') r n (c1 + c2) v := by
  have hb : EvU (ext (ext ρ0 f) m') (recInner s) r _ (0 + (0 + 0 + c1) + c2) _ :=
    EvU.app (.const s) (.app (.var _) (.var _) h1) h2
  have := lamA_evalU hb
  rw [ecopies_recInner] at this
  exact ⟨_, _, .tstem (this.cast rfl (by omega) rfl)⟩

theorem recG_leaf (s b f : Tree) : EvalU (recG s b f) leaf b 1 0 0 := .tleaf _ _ _

theorem recG_fork (s b f u v : Tree) : EvalU (recG s b f) (fork u v) b 3 0 0 :=
  .tfork (.k _ _) (.k _ _)

theorem stems_succ_le_size : ∀ t : Tree, CopyIter.stems t + 1 ≤ size t
  | leaf => by simp [CopyIter.stems, size]
  | stem t => by have := stems_succ_le_size t; simp only [CopyIter.stems, size]; omega
  | fork _ _ => by simp [CopyIter.stems, size]

/-- **The iteration, with potentials.** If `s` realizes `B ⊸ B` with potential
`cs` and `b` realizes `B` with potential `cb`, then on every tree `x` the
iterator answers with a realizer of `B`, and its counted copies plus the
potential of its answer are at most `cb + (cs + 1) · (stems x + 1)`: one copy
per unfolding of the fixed point, which unfolds `stems x + 1` times, and `cs`
per run of the step. -/
theorem rec_run {B : Ty} {s b : Tree} {cs cb : Nat} (hs : Real (.arr B B) cs s)
    (hb : Real B cb b) : ∀ x, ∃ r w c vol m', EvalU (recT s b) x r w c vol ∧ Real B m' r ∧
      c + m' ≤ cb + (cs + 1) * (CopyIter.stems x + 1) := by
  intro x
  obtain ⟨nF, hF⟩ := recF_eval s b (recT s b)
  induction x with
  | leaf =>
    obtain ⟨n, hn⟩ := GradedLob.fixA_run hF (recG_leaf s b _)
    refine ⟨b, n, _, _, cb, hn, hb, ?_⟩
    simp only [CopyIter.stems]; omega
  | fork u v _ _ =>
    obtain ⟨n, hn⟩ := GradedLob.fixA_run hF (recG_fork s b _ u v)
    refine ⟨b, n, _, _, cb, hn, hb, ?_⟩
    simp only [CopyIter.stems]; omega
  | stem m' ih =>
    obtain ⟨r1, w1, c1, v1, m1, h1, hR1, hk1⟩ := ih
    obtain ⟨r, w2, c2, v2, m2, h2, hR, hk2⟩ := hs m1 r1 hR1
    obtain ⟨n3, v3, h3⟩ := recG_stem (b := b) h1 h2
    obtain ⟨n, hn⟩ := GradedLob.fixA_run hF h3
    refine ⟨r, n, _, _, m2, hn, hR, ?_⟩
    simp only [CopyIter.stems, Nat.mul_succ] at hk1 ⊢
    omega

/-- **The iterator realizes `data k ⊸ B`** with potential `cb`, whenever the
step realizes `B ⊸ B` with potential `cs`, the base realizes `B` with
potential `cb`, and `cs + 1 ≤ k`. -/
theorem rec_real {B : Ty} {s b : Tree} {cs cb k : Nat} (hs : Real (.arr B B) cs s)
    (hb : Real B cb b) (hk : cs + 1 ≤ k) : Real (.arr (.data k) B) cb (recT s b) := by
  intro m x hx
  obtain ⟨r, w, c, vol, m', hr, hR, hle⟩ := rec_run hs hb x
  refine ⟨r, w, c, vol, m', hr, hR, ?_⟩
  simp only [Real] at hx
  have := Nat.mul_le_mul hk (stems_succ_le_size x)
  omega

/-- The iterator computes `s` applied `stems x` times to `b`, when `s` computes `f`. -/
def powF (f : Tree → Tree) : Nat → Tree → Tree
  | 0, b => b
  | n + 1, b => f (powF f n b)

theorem rec_fun {s b : Tree} (f : Tree → Tree) (hs : ∀ d, ∃ w c vol, EvalU s d (f d) w c vol) :
    ∀ x, ∃ w c vol, EvalU (recT s b) x (powF f (CopyIter.stems x) b) w c vol := by
  intro x
  obtain ⟨nF, hF⟩ := recF_eval s b (recT s b)
  induction x with
  | leaf =>
    obtain ⟨n, hn⟩ := GradedLob.fixA_run hF (recG_leaf s b _)
    exact ⟨n, _, _, hn⟩
  | fork u v _ _ =>
    obtain ⟨n, hn⟩ := GradedLob.fixA_run hF (recG_fork s b _ u v)
    exact ⟨n, _, _, hn⟩
  | stem m' ih =>
    obtain ⟨w1, c1, v1, h1⟩ := ih
    obtain ⟨w2, c2, v2, h2⟩ := hs (powF f (CopyIter.stems m') b)
    obtain ⟨n3, v3, h3⟩ := recG_stem (b := b) h1 h2
    obtain ⟨n, hn⟩ := GradedLob.fixA_run hF h3
    exact ⟨n, _, _, hn⟩

/-! ## Every run pays one copy per unfolding of this iterator -/

theorem recF_det {s b f G : Tree} {n c v : Nat} (h : EvalU (recF s b) f G n c v) :
    G = recG s b f := by
  obtain ⟨n', h'⟩ := recF_eval s b f
  exact h.eval.det h'.eval

/-- **Every run of the iterator on `x` counts at least `(q + 1) · stems x + 1`
copies**, if every run of the step counts at least `q`. -/
theorem rec_copies_ge {s b : Tree} {q : Nat}
    (hs : ∀ v r n c vol, EvalU s v r n c vol → q ≤ c) :
    ∀ x r n c vol, EvalU (recT s b) x r n c vol → (q + 1) * CopyIter.stems x + 1 ≤ c := by
  intro x
  induction x with
  | leaf => intro r n c vol h; obtain ⟨_, _, _, _, _, _, _, _, _, l⟩ := GradedLob.fixA_copies_ge h; simp [CopyIter.stems]; omega
  | fork u v _ _ => intro r n c vol h; obtain ⟨_, _, _, _, _, _, _, _, _, l⟩ := GradedLob.fixA_copies_ge h; simp [CopyIter.stems]; omega
  | stem m' ih =>
    intro r n c vol h
    obtain ⟨G, _, c1, _, _, c2, _, hG, hx, l⟩ := GradedLob.fixA_copies_ge h
    have eG := recF_det hG
    subst eG
    cases hx with
    | tstem hC =>
      -- the closure `S (K s) (S (K f) I)` on `m'`
      obtain ⟨_, t1, _, _, _, _, cA, _, _, cs', _, hKs, hA, hs1, lA, -⟩ := GradedLob.EvalU.s_inv hC
      have eKs := GradedLob.k_inv hKs
      subst eKs
      obtain ⟨_, _, _, _, _, _, _, _, _, cf, _, hK, hI, hf, lB, -⟩ := GradedLob.EvalU.s_inv hA
      have eI : _ = m' := hI.eval.det (Expr.idTr_evalU m').eval
      have eK := GradedLob.k_inv hK
      subst eI eK
      have h1 := ih _ _ _ _ hf
      have h2 := hs _ _ _ _ _ hs1
      simp only [CopyIter.stems, Nat.mul_succ] at h1 ⊢
      omega

/-- **The per-node grade of the iterator cannot be lowered.** If every run of
the step counts at least `q` copies, and the iterator realizes `data k ⊸ B`
with some potential, then `q + 1 ≤ k`. -/
theorem rec_grade_tight {B : Ty} {s b : Tree} {q k c0 : Nat}
    (hs : ∀ v r n c vol, EvalU s v r n c vol → q ≤ c)
    (h : Real (.arr (.data k) B) c0 (recT s b)) : q + 1 ≤ k := by
  apply Nat.lt_of_not_le
  intro hkq
  let N := c0 + q
  obtain ⟨r, w, c, vol, m', hr, _, hle⟩ := h (k * size (num N)) (num N) (Nat.le_refl _)
  have hge := rec_copies_ge hs _ _ _ _ _ hr
  rw [CopyIter.stems_num] at hge
  rw [size_num] at hle
  have e1 : (q + 1) * N = q * N + N := by rw [Nat.add_mul, Nat.one_mul]
  have e2 : k * (N + 1) = k * N + k := by rw [Nat.mul_succ]
  have e3 : k * N ≤ q * N := Nat.mul_le_mul_right _ hkq
  omega

/-! ## A per-unfolding rule for an arbitrary fixed point is unsound -/

/-- **The affine fixed point of the identity has no run**, on any argument. -/
theorem fixA_id_diverges : ∀ c x r n vol,
    ¬ EvalU (GradedLob.fixA CopyTyped.idTr) x r n c vol := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    intro x r n vol h
    obtain ⟨G, _, c1, _, _, c2, _, hG, hx, l⟩ := GradedLob.fixA_copies_ge h
    have eG : G = GradedLob.fixA CopyTyped.idTr := hG.eval.det (Expr.idTr_evalU _).eval
    subst eG
    exact ih c2 (by omega) _ _ _ _ hx

/-- **A rule typing the fixed point of every realizer of `T ⊸ T`, at
`T = data k ⊸ B`, with any grade, would be unsound**: the triage identity
realizes `(data k ⊸ B) ⊸ (data k ⊸ B)` with potential zero, and its affine
fixed point realizes `data k ⊸ B` at no potential `n`, for every `k` and `B`,
since it has no run on a leaf. -/
theorem fix_rule_unsound (k : Nat) (B : Ty) :
    Real (.arr (.arr (.data k) B) (.arr (.data k) B)) 0 CopyTyped.idTr ∧
    ∀ n, ¬ Real (.arr (.data k) B) n (GradedLob.fixA CopyTyped.idTr) := by
  refine ⟨idTr_real _, fun n h => ?_⟩
  obtain ⟨r, w, c, vol, m', hr, _, _⟩ := h (k * size leaf) leaf (Nat.le_refl _)
  exact fixA_id_diverges c leaf r w vol hr

/-! ## The typing judgement -/

/-- Extend a context. -/
def extTy {V : Type} (Γ : V → Ty) (A : Ty) : Option V → Ty
  | none => A
  | some x => Γ x

/-- The empty context. -/
def Γ0 : Empty → Ty := fun e => nomatch e

/-- `Typed Γ e A c`: in context `Γ`, the term `e` (of `Tree.CopyTyped.Tm`,
compiled by `Tree.CopyIter.compileA`) has type `A` with static copy budget `c`.

* `lam`: a variable bound at `A` and used at most `u` times gives a function
  from `bang u A`; the budget grows by the application nodes of the compiled
  body that use the variable on both sides (`Tree.Expr.ecopies`), each one
  counted copy. With `Sub.one` a variable used once needs no `bang`; with
  `Sub.dataBang` a variable of type `data k'` used `u` times may be bound by
  `data k` when `u · k' ≤ k`.
* `prom`: a term with no free variable may be promoted to `bang u` at `u`
  times its budget.
* `recur`: the iterator of a closed step `s : B ⊸ B` (budget `cs`) and a closed
  base `b : B` (budget `cb`) has type `data k ⊸ B` with budget `cb`, when
  `cs + 1 ≤ k`: per node of the argument, one run of the step and one copy
  of the fixed point.
* `close`: a closed abstraction may be used as the constant it compiles to.
* constants: data, copy-free trees at `data k ⊸ data j` (`j ≤ k`), pairing,
  the triage identity at every `A ⊸ A`. -/
inductive Typed : {V : Type} → (V → Ty) → CopyTyped.Tm V → Ty → Nat → Prop where
  | var {V : Type} {Γ : V → Ty} (x : V) : Typed Γ (.var x) (Γ x) 0
  | data {V : Type} {Γ : V → Ty} (t : Tree) (k : Nat) : Typed Γ (.const t) (.data k) (k * size t)
  | fn {V : Type} {Γ : V → Ty} {t : Tree} {k j : Nat} : CopyIter.CopyFree t → j ≤ k →
      Typed Γ (.const t) (.arr (.data k) (.data j)) (j * size t)
  | pair {V : Type} {Γ : V → Ty} {k j : Nat} : j ≤ k →
      Typed Γ (.const leaf) (.arr (.data k) (.arr (.data k) (.data j))) j
  | idc {V : Type} {Γ : V → Ty} (A : Ty) : Typed Γ (.const CopyTyped.idTr) (.arr A A) 0
  | app {V : Type} {Γ : V → Ty} {e1 e2 : CopyTyped.Tm V} {A B : Ty} {c1 c2 : Nat} :
      Typed Γ e1 (.arr A B) c1 → Typed Γ e2 A c2 → Typed Γ (.app e1 e2) B (c1 + c2)
  | lam {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm (Option V)} {A B : Ty} {c u : Nat} :
      Typed (extTy Γ A) e B c → CopyTyped.uses e ≤ u →
      Typed Γ (.lam e) (.arr (.bang u A) B) (c + ecopies (CopyIter.compileA e))
  | tri {V : Type} {Γ : V → Ty} {w x y : CopyTyped.Tm V} {k : Nat} {B : Ty} {cw cx cy : Nat} :
      Typed Γ w B cw → Typed Γ x (.arr (.data k) B) cx →
      Typed Γ y (.arr (.data k) (.arr (.data k) B)) cy →
      Typed Γ (.tri w x y) (.arr (.data k) B) (cw + cx + cy)
  | prom {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm V} {A : Ty} {c u : Nat} :
      Typed Γ e A c → CopyTyped.pot (fun _ => 1) e = 0 → 1 ≤ u →
      Typed Γ e (.bang u A) (u * c)
  | close {V : Type} {Γ : V → Ty} {b : CopyTyped.Tm (Option Empty)} {A : Ty} {c : Nat} :
      Typed Γ0 (.lam b) A c → Typed Γ (.const (CopyIter.stepOf b)) A c
  | recur {V : Type} {Γ : V → Ty} {s t : Tree} {B : Ty} {cs cb k : Nat} :
      Typed Γ0 (.const s) (.arr B B) cs → Typed Γ0 (.const t) B cb → cs + 1 ≤ k →
      Typed Γ (.const (recT s t)) (.arr (.data k) B) cb
  | sub {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm V} {A A' : Ty} {c c' : Nat} :
      Typed Γ e A c → Sub A A' → c ≤ c' → Typed Γ e A' c'

/-! ## The fundamental lemma -/

theorem tri_real {k : Nat} {B : Ty} {w x y : Tree} {mw mx my : Nat} (hw : Real B mw w)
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

/-- A term with no free occurrence draws no potential. -/
theorem pot_eq_zero : ∀ {V : Type} (μ ν : V → Nat) (e : CopyTyped.Tm V),
    (∀ x, ν x = 0 → μ x = 0) → CopyTyped.pot ν e = 0 → CopyTyped.pot μ e = 0
  | _, _, _, .var x, h, h0 => h x h0
  | _, _, _, .const _, _, _ => rfl
  | _, μ, ν, .app a b, h, h0 => by
    simp only [CopyTyped.pot] at h0 ⊢
    rw [pot_eq_zero μ ν a h (by omega), pot_eq_zero μ ν b h (by omega)]
  | _, μ, ν, .lam e, h, h0 => by
    simp only [CopyTyped.pot] at h0 ⊢
    exact pot_eq_zero (CopyTyped.extN μ 0) (CopyTyped.extN ν 0) e
      (by intro x; cases x with | none => intro _; rfl | some y => exact h y) h0
  | _, μ, ν, .tri w x y, h, h0 => by
    simp only [CopyTyped.pot] at h0 ⊢
    rw [pot_eq_zero μ ν w h (by omega), pot_eq_zero μ ν x h (by omega),
      pot_eq_zero μ ν y h (by omega)]

/-- **The fundamental lemma.** If every variable's value realizes its type
with the given potential, a typed term evaluates, and its counted copies plus
the potential of its value are at most its budget plus the potential it
draws from the context, counted once per occurrence. -/
theorem Typed.sound {V : Type} {Γ : V → Ty} {e : CopyTyped.Tm V} {A : Ty} {c : Nat}
    (h : Typed Γ e A c) :
    ∀ (ρ : V → Tree) (μ : V → Nat), (∀ x, Real (Γ x) (μ x) (ρ x)) →
      ∃ r n k vol m, EvU ρ (CopyIter.compileA e) r n k vol ∧ Real A m r ∧
        k + m ≤ c + CopyTyped.pot μ e := by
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
  | idc A =>
    intro ρ μ _
    exact ⟨_, 0, 0, 0, 0, .const _, idTr_real A, by simp [CopyTyped.pot]⟩
  | app _ _ ih1 ih2 =>
    intro ρ μ hρ
    obtain ⟨f, n1, k1, v1, m1, h1, hf, hk1⟩ := ih1 ρ μ hρ
    obtain ⟨v, n2, k2, v2, m2, h2, hv, hk2⟩ := ih2 ρ μ hρ
    obtain ⟨r, n3, k3, v3, m3, h3, hr, hk3⟩ := hf m2 v hv
    refine ⟨r, _, k1 + k2 + k3, _, m3, .app h1 h2 h3, hr, ?_⟩
    simp only [CopyTyped.pot]
    omega
  | @lam V Γ e A B c u _ hu ih =>
    intro ρ μ hρ
    obtain ⟨nb, hb⟩ := absA_evU ρ (CopyIter.compileA e)
    refine ⟨lamA ρ (CopyIter.compileA e), nb, 0, 0,
      c + ecopies (CopyIter.compileA e) + CopyTyped.pot (CopyTyped.extN μ 0) e, hb, ?_,
      by simp [CopyTyped.pot]⟩
    intro mv v hv
    obtain ⟨a, ha, hle⟩ := hv
    have henv : ∀ x, Real (extTy Γ A x) (CopyTyped.extN μ a x) (ext ρ v x) := by
      intro x
      cases x with
      | none => exact ha
      | some x => exact hρ x
    obtain ⟨r, n, kk, vol, m', hr, hR, hk⟩ := ih (ext ρ v) (CopyTyped.extN μ a) henv
    have hl := lamA_evalU hr
    refine ⟨r, _, _, _, m', hl, hR, ?_⟩
    rw [CopyTyped.pot_extN] at hk
    have h1 : a * CopyTyped.uses e ≤ a * u := Nat.mul_le_mul_left a hu
    rw [Nat.mul_comm a u] at h1
    omega
  | tri _ _ _ ihw ihx ihy =>
    intro ρ μ hρ
    obtain ⟨w', nw, kw, vw, mw, hw, hRw, hkw⟩ := ihw ρ μ hρ
    obtain ⟨x', nx, kx, vx, mx, hx, hRx, hkx⟩ := ihx ρ μ hρ
    obtain ⟨y', ny, ky, vy, my, hy, hRy, hky⟩ := ihy ρ μ hρ
    obtain ⟨n, hn⟩ := tri_evU hw hx hy
    refine ⟨_, n, _, _, mw + mx + my, hn, tri_real hRw hRx hRy, ?_⟩
    simp only [CopyTyped.pot]
    omega
  | @prom V Γ e A c u _ hcl hu ih =>
    intro ρ μ hρ
    obtain ⟨r, n, k, vol, m, hr, hR, hle⟩ := ih ρ μ hρ
    have h0 : CopyTyped.pot μ e = 0 := pot_eq_zero μ _ e (by intro x h; simp at h) hcl
    rw [h0] at hle ⊢
    simp only [Nat.add_zero] at hle ⊢
    refine ⟨r, n, k, vol, u * m, hr, ⟨m, hR, Nat.le_refl _⟩, ?_⟩
    have h1 := Nat.mul_le_mul_left u hle
    have h2 : k ≤ u * k := Nat.le_mul_of_pos_left k hu
    rw [Nat.mul_add] at h1
    omega
  | @close V Γ b A c _ ih =>
    intro ρ μ _
    obtain ⟨r, n, k, vol, m, hr, hR, hle⟩ := ih ρ0 (fun e => nomatch e) (fun e => nomatch e)
    rw [CopyTyped.pot_closed] at hle
    have er : r = CopyIter.stepOf b := hr.ev.det (absA_ev ρ0 (CopyIter.compileA b))
    subst er
    exact ⟨_, 0, 0, 0, c, .const _, hR.mono (by omega), by simp [CopyTyped.pot]⟩
  | @recur V Γ s t B cs cb k _ _ hk ihs iht =>
    intro ρ μ _
    obtain ⟨rs, _, ks, _, ms, hrs, hRs, hles⟩ := ihs ρ0 (fun e => nomatch e) (fun e => nomatch e)
    obtain ⟨rt, _, kt, _, mt, hrt, hRt, hlet⟩ := iht ρ0 (fun e => nomatch e) (fun e => nomatch e)
    rw [CopyTyped.pot_closed] at hles hlet
    cases hrs
    cases hrt
    exact ⟨_, 0, 0, 0, cb, .const _, rec_real (hRs.mono (by omega)) (hRt.mono (by omega)) hk,
      by simp [CopyTyped.pot]⟩
  | sub _ hs hc ih =>
    intro ρ μ hρ
    obtain ⟨r, n, k, vol, m, hr, hR, hle⟩ := ih ρ μ hρ
    exact ⟨r, n, k, vol, m, hr, Real.sub hs hR, by omega⟩

/-! ## Closed programs: copies bounded by the type -/

/-- **A typed closed program of type `data k ⊸ B` with budget `c` makes at most
`c + k · |x|` counted copies on the input `x`**, those made in building the
program included: its compiled expression evaluates to a tree `P` with `k0`
copies, and `P` runs on every `x` with `cnt` copies, `k0 + cnt ≤ c + k |x|`. -/
theorem closed_copies {p : CopyTyped.Tm Empty} {k c : Nat} {B : Ty}
    (h : Typed Γ0 p (.arr (.data k) B) c) :
    ∃ P n0 k0 v0, EvU ρ0 (CopyIter.compileA p) P n0 k0 v0 ∧
      ∀ x, ∃ r n cnt vol, EvalU P x r n cnt vol ∧ k0 + cnt ≤ c + k * size x := by
  obtain ⟨P, n0, k0, v0, m, hP, hR, hle⟩ :=
    h.sound ρ0 (fun e => nomatch e) (fun e => nomatch e)
  rw [CopyTyped.pot_closed] at hle
  refine ⟨P, n0, k0, v0, hP, fun x => ?_⟩
  obtain ⟨r, w, cnt, vol, m', hr, _, hk⟩ := hR (k * size x) x (Nat.le_refl _)
  exact ⟨r, w, cnt, vol, hr, by omega⟩

/-- For a constant program the tree is the constant. -/
theorem const_copies {P : Tree} {k c : Nat} {B : Ty}
    (h : Typed Γ0 (.const P) (.arr (.data k) B) c) (x : Tree) :
    ∃ r n cnt vol, EvalU P x r n cnt vol ∧ cnt ≤ c + k * size x := by
  obtain ⟨P', _, k0, _, hP, hx⟩ := closed_copies h
  cases hP
  obtain ⟨r, n, cnt, vol, hr, hle⟩ := hx x
  exact ⟨r, n, cnt, vol, hr, by omega⟩

/-- **And so in work at most `2^(c + k |x|) · (3 (|P| + |x|) + 1)`**, by
`Tree.EvalU.cost_le`. The bound is exponential in the input: counted copies
are not cost (`dbl_size`). -/
theorem closed_work {p : CopyTyped.Tm Empty} {k c : Nat} {B : Ty}
    (h : Typed Γ0 p (.arr (.data k) B) c) :
    ∃ P, (∃ n0 k0 v0, EvU ρ0 (CopyIter.compileA p) P n0 k0 v0) ∧
      ∀ x, ∃ r n, EvalC P x r n ∧
        n + 3 * size r ≤ 2 ^ (c + k * size x) * (3 * (size P + size x) + 1) := by
  obtain ⟨P, n0, k0, v0, hP, hx⟩ := closed_copies h
  refine ⟨P, ⟨n0, k0, v0, hP⟩, fun x => ?_⟩
  obtain ⟨r, n, cnt, vol, hr, hle⟩ := hx x
  have hb := hr.cost_le
  have hpow : 2 ^ cnt ≤ 2 ^ (c + k * size x) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨r, n, hr.evalC, Nat.le_trans hb (Nat.mul_le_mul_right _ hpow)⟩

/-! ## Examples

`countT = recT △ △` iterates the successor `△` on a leaf: on `num n` it
answers `num n`. Its type `data 1 ⊸ data 0` says `n + 1` copies on `num n`;
every run makes at least `n + 1`. -/

/-- The iterator of the successor. -/
def countT : Tree := recT leaf leaf

theorem count_typed : Typed Γ0 (.const countT) (.arr (.data 1) (.data 0)) 0 :=
  .recur (cs := 0) (.fn CopyIter.leaf_copyFree (Nat.le_refl 0)) (.data leaf 0) (by decide)

theorem powF_stem : ∀ n, powF stem n leaf = num n
  | 0 => rfl
  | n + 1 => by simp [powF, num, powF_stem n]

/-- **The bound of the type is attained exactly**: on `num n`, `countT` has a
run answering `num n` with `n + 1` counted copies, which is
`0 + 1 · |num n|`, and every run counts at least `n + 1`. -/
theorem count_copies (n : Nat) :
    (∃ w c vol, EvalU countT (num n) (num n) w c vol ∧ c = n + 1) ∧
    ∀ r w c vol, EvalU countT (num n) r w c vol → n + 1 ≤ c := by
  have lower : ∀ r w c vol, EvalU countT (num n) r w c vol → n + 1 ≤ c := by
    intro r w c vol h
    have := rec_copies_ge (q := 0) (s := leaf) (b := leaf) (fun _ _ _ _ _ _ => Nat.zero_le _)
      _ _ _ _ _ h
    rw [CopyIter.stems_num] at this
    omega
  refine ⟨?_, lower⟩
  obtain ⟨r, w, c, vol, hr, hle⟩ := const_copies count_typed (num n)
  obtain ⟨w', c', vol', hr'⟩ := rec_fun (s := leaf) (b := leaf) stem
    (fun d => ⟨_, _, _, EvalU.leaf d⟩) (num n)
  rw [CopyIter.stems_num, powF_stem] at hr'
  have er : r = num n := (hr.eval.det hr'.eval)
  subst er
  have := lower _ _ _ _ hr
  rw [size_num] at hle
  exact ⟨w, c, vol, hr, by omega⟩

/-- **The grade `1` is the least**: `countT` realizes `data k ⊸ data 0` with
some potential exactly when `1 ≤ k`. The `+ 1` of the rule `recur` is the copy
of the fixed point, the shift of `GradedLob.ulob`. -/
theorem count_grade_iff (k : Nat) :
    (∃ c, Real (.arr (.data k) (.data 0)) c countT) ↔ 1 ≤ k := by
  constructor
  · rintro ⟨c, h⟩
    exact rec_grade_tight (q := 0) (fun _ _ _ _ _ _ => Nat.zero_le _) h
  · intro hk
    exact ⟨0, rec_real (cs := 0) (copyFree_real CopyIter.leaf_copyFree (Nat.le_refl 0))
      (Nat.zero_le _) (by omega)⟩

/-! `dblT = recT (λd. △ d d) △` doubles: on `num n` it answers the complete
binary tree of depth `n`. The step uses its argument twice, at one counted
copy; its type `data 2 ⊸ data 0` says `2 (n + 1)` copies on `num n`, every run
makes at least `2 n + 1`, and the answer has size at least `2^n`. -/

/-- The doubling step `λd. △ d d` is typed at `data 0 ⊸ data 0` with budget
one: the copy of `d`. -/
theorem dblStep_typed : Typed Γ0 (.lam CopyIter.dblStep) (.arr (.data 0) (.data 0)) 1 := by
  have hb : Typed (extTy Γ0 (.data 0)) CopyIter.dblStep (.data 0) (0 + 0 + 0) :=
    .app (.app (.pair (Nat.le_refl 0)) (.var none)) (.var none)
  have hl := Typed.lam (u := 2) hb (by decide)
  refine .sub hl (.arr (.dataBang (by decide)) (Sub.refl _)) ?_
  decide

/-- The doubling iterator. -/
def dblT : Tree := recT (CopyIter.stepOf CopyIter.dblStep) leaf

theorem dbl_typed : Typed Γ0 (.const dblT) (.arr (.data 2) (.data 0)) 0 :=
  .recur (.close dblStep_typed) (.data leaf 0) (by decide)

/-- Every run of the doubling step counts a copy: neither branch of its
S step is uniform. -/
theorem dblStep_copies_pos {v r : Tree} {n c vol : Nat}
    (h : EvalU (CopyIter.stepOf CopyIter.dblStep) v r n c vol) : 1 ≤ c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, hc⟩ := GradedLob.EvalU.s_inv h
  rcases hc with hc | hc | hc
  · omega
  · exact absurd hc (GradedLob.not_uniform_ap (k := 20) (a := .leaf) (b := .stem .leaf)
      (by decide) (by decide) (by decide))
  · exact absurd hc (GradedLob.not_uniform_ap (k := 20) (a := .leaf) (b := .stem .leaf)
      (by decide) (by decide) (by decide))

theorem size_powF_dbl : ∀ n, 2 ^ n ≤ size (powF (fun d => fork d d) n leaf)
  | 0 => by simp [powF, size]
  | n + 1 => by
    have := size_powF_dbl n
    simp only [powF, size, Nat.pow_succ]
    omega

/-- **Counted copies are linear, size is exponential.** On `num n`, `dblT`
has a run with at most `2 (n + 1)` counted copies (its type's bound,
`0 + 2 · |num n|`), every run counts at least `2 n + 1`, and the answer has
size at least `2^n`. -/
theorem dbl_size (n : Nat) :
    (∃ r w c vol, EvalU dblT (num n) r w c vol ∧ c ≤ 2 * (n + 1)) ∧
    (∀ r w c vol, EvalU dblT (num n) r w c vol → 2 * n + 1 ≤ c ∧ 2 ^ n ≤ size r) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨r, w, c, vol, hr, hle⟩ := const_copies dbl_typed (num n)
    rw [size_num] at hle
    exact ⟨r, w, c, vol, hr, by omega⟩
  · intro r w c vol h
    have hc := rec_copies_ge (q := 1) (b := leaf) (fun _ _ _ _ _ h => dblStep_copies_pos h)
      _ _ _ _ _ h
    rw [CopyIter.stems_num] at hc
    obtain ⟨w', c', vol', hr'⟩ := rec_fun (s := CopyIter.stepOf CopyIter.dblStep) (b := leaf)
      (fun d => fork d d) (fun d => CopyIter.dbl_eval d) (num n)
    rw [CopyIter.stems_num] at hr'
    have er := h.eval.det hr'.eval
    subst er
    exact ⟨by omega, size_powF_dbl n⟩

/-- The doubling iterator needs grade `2` per node: no type `data k ⊸ B` with
`k ≤ 1` is realized by it. -/
theorem dbl_grade_tight {k c : Nat} {B : Ty} (h : Real (.arr (.data k) B) c dblT) : 2 ≤ k :=
  rec_grade_tight (q := 1) (fun _ _ _ _ _ h => dblStep_copies_pos h) h

/-! `twice = λf x. f (f x)` is not typable in `Tree.CopyTyped`
(`CopyTyped.twice_untypable`). Here it is typed with `f` at `bang 2`. -/

def twiceTm {V : Type} : CopyTyped.Tm V :=
  .lam (.lam (.app (.var (some none)) (.app (.var (some none)) (.var none))))

theorem twice_typed {V : Type} (Γ : V → Ty) :
    Typed Γ twiceTm
      (.arr (.bang 2 (.arr (.data 0) (.data 0))) (.arr (.data 0) (.data 0))) 1 := by
  have hin : Typed (extTy (extTy Γ (.arr (.data 0) (.data 0))) (.data 0))
      (.app (.var (some none)) (.app (.var (some none)) (.var none))) (.data 0) (0 + (0 + 0)) :=
    .app (.var _) (.app (.var _) (.var _))
  have h1 := Typed.lam (u := 1) hin (by simp [CopyTyped.uses, CopyTyped.pot, CopyTyped.extN])
  have h2 : Typed (extTy Γ (.arr (.data 0) (.data 0)))
      (.lam (.app (.var (some none)) (.app (.var (some none)) (.var none))))
      (.arr (.data 0) (.data 0)) 0 :=
    .sub h1 (.arr .one (Sub.refl _)) (by simp [CopyIter.compileA, ecopies, occ])
  have h3 := Typed.lam (u := 2) h2 (by simp [CopyTyped.uses, CopyTyped.pot, CopyTyped.extN])
  exact .sub h3 (Sub.refl _) (by simp [CopyIter.compileA, absA, ecopies, occ])

/-- `λx. twice isFork x`, with the copy-free constant promoted to `bang 2`. -/
def twiceIsFork : CopyTyped.Tm Empty :=
  .lam (.app (.app twiceTm (.const isForkT)) (.var none))

theorem twiceIsFork_typed : Typed Γ0 twiceIsFork (.arr (.data 0) (.data 0)) 1 := by
  have hf : Typed (extTy Γ0 (.data 0)) (.const isForkT) (.arr (.data 0) (.data 0)) (0 * size isForkT) :=
    .fn (CopyIter.inert_copyFree CopyTyped.isForkT_inert) (Nat.le_refl 0)
  have hp := Typed.prom (u := 2) hf rfl (by decide)
  have hb := Typed.app (.app (twice_typed _) hp) (.var none)
  have hl := Typed.lam (u := 1) hb (by decide)
  exact .sub hl (.arr .one (Sub.refl _)) (by decide)

/-- The compiled program `λx. twice isFork x`. -/
def twiceIsForkT : Tree := CopyIter.stepOf
  (.app (.app twiceTm (.const isForkT)) (.var none))

/-- **It makes at most one counted copy on any input**, the copy of `f` in
`twice`. -/
theorem twiceIsFork_copies (x : Tree) :
    ∃ r n cnt vol, EvalU twiceIsForkT x r n cnt vol ∧ cnt ≤ 1 := by
  obtain ⟨P, _, k0, _, hP, hx⟩ := closed_copies twiceIsFork_typed
  have eP : P = twiceIsForkT := hP.ev.det (absA_ev ρ0 _)
  subst eP
  obtain ⟨r, n, cnt, vol, hr, hle⟩ := hx x
  exact ⟨r, n, cnt, vol, hr, by omega⟩

/-- The three programs run as described, checked by evaluation. -/
theorem examples_spec :
    ap 400 countT (num 3) = some (num 3) ∧
    ap 400 dblT (num 2) = some (fork (fork leaf leaf) (fork leaf leaf)) ∧
    ap 400 twiceIsForkT leaf = (ap 400 isForkT leaf).bind (ap 400 isForkT) ∧
    ap 400 twiceIsForkT (stem leaf) = (ap 400 isForkT (stem leaf)).bind (ap 400 isForkT) ∧
    ap 400 twiceIsForkT (fork leaf leaf) =
      (ap 400 isForkT (fork leaf leaf)).bind (ap 400 isForkT) := by
  decide

end CopyGrade
end Tree
end TreeCalculus

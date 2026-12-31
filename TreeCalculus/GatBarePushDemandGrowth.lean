/-
# A literal exponential supplying-premise counterroute

An original identity box-congruence axiom is an opaque endomorphism of a
fixed original box. Typed K/S doubling composes that endomorphism 2^n
times from a source with n copies of one fixed combinator. The resulting
box proof is the literal supplied argument of an original R1 node.

This falsifies every uniform linear bound on the size of THIS normalized
supplying witness. It does not falsify existence of another cheap proof:
the same fixed boxed K theorem already has a cheap necessitation proof.

Not proved here. No lower bound on minimum proof size, no counterexample
to the diagonal target and no estimate of arbitrary normalization cost.
NEW c2 original-checker source, unbuilt and unreviewed.
-/
import TreeCalculus.GatBarePushRelevant

namespace TreeCalculus
namespace Gat

def gbpDemandReach (p q : Tree) : Prop := ∃ a b, gbpDemandSteps p q a b

theorem gbpDemandReach_refl (p : Tree) : gbpDemandReach p p := ⟨0, 0, .refl p⟩

theorem gbpDemandReach_one {p q : Tree} {a b : Nat}
    (h : gbpDemandStep p q a b) : gbpDemandReach p q := ⟨a, b, .one h⟩

theorem gbpDemandReach_trans {p q r : Tree}
    (h1 : gbpDemandReach p q) (h2 : gbpDemandReach q r) : gbpDemandReach p r := by
  obtain ⟨a, b, h1⟩ := h1
  obtain ⟨c, d, h2⟩ := h2
  exact ⟨a + c, b + d, .trans h1 h2⟩

theorem gbpDemandReach_left {p q : Tree} (h : gbpDemandReach p q) (r : Tree) :
    gbpDemandReach (gpwPMP p r) (gpwPMP q r) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, gbpDemandSteps_left h r⟩

theorem gbpDemandReach_right (r : Tree) {p q : Tree} (h : gbpDemandReach p q) :
    gbpDemandReach (gpwPMP r p) (gpwPMP r q) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, gbpDemandSteps_right r h⟩

theorem gbpDemand_I (A p : Tree) : gbpDemandReach (gpwPMP (gbpIProof A) p) p := by
  exact gbpDemandReach_trans
    (gbpDemandReach_one (.s A (gpwImp A A) A (gpwPK A (gpwImp A A)) (gpwPK A A) p))
    (gbpDemandReach_one (.k A (gpwImp A A) p (gpwPMP (gpwPK A A) p)))

/-- Original typed B: f g x becomes f (g x). Every annotation is an
original K/S formula; there is no added composition axiom. -/
def gbpDemandB (A : Tree) : Tree :=
  let F := gpwImp A A
  let H := gpwImp A F
  let J := gpwImp F F
  gpwPMP (gpwPMP (gpwPS F H J)
    (gpwPMP (gpwPK (gpwSAx A A A) F) (gpwPS A A A))) (gpwPK F A)

theorem gbpDemandB_native (A : Tree) :
    let F := gpwImp A A
    GpwChkR gpbAx .leaf (gbpDemandB A) (gpwImp F (gpwImp F F)) (gbpDemandB A).size := by
  exact gbpClosed_R_size (.mp (.mp (.s .leaf _ _ _)
    (.mp (.k .leaf _ _) (.s .leaf A A A))) (.k .leaf _ _))

theorem gbpDemand_B (A f g x : Tree) :
    gbpDemandReach (gpwPMP (gpwPMP (gpwPMP (gbpDemandB A) f) g) x)
      (gpwPMP f (gpwPMP g x)) := by
  let F := gpwImp A A
  let H := gpwImp A F
  let J := gpwImp F F
  let p := gpwPMP (gpwPK (gpwSAx A A A) F) (gpwPS A A A)
  let q := gpwPK F A
  have h1 := gbpDemandReach_left (gbpDemandReach_left
    (gbpDemandReach_one (.s F H J p q f)) g) x
  have h2 := gbpDemandReach_left (gbpDemandReach_left (gbpDemandReach_left
    (gbpDemandReach_one (.k (gpwSAx A A A) F (gpwPS A A A) f)) (gpwPMP q f)) g) x
  have h3 := gbpDemandReach_one (.s A A A (gpwPMP q f) g x)
  have h4 := gbpDemandReach_left (gbpDemandReach_one (.k F A f x)) (gpwPMP g x)
  exact gbpDemandReach_trans (gbpDemandReach_trans (gbpDemandReach_trans h1 h2) h3) h4

/-- Original typed doubling, f x becoming f (f x). -/
def gbpDemandD (A : Tree) : Tree :=
  let F := gpwImp A A
  gpwPMP (gpwPMP (gpwPS F F F) (gbpDemandB A)) (gbpIProof F)

theorem gbpDemandD_native (A : Tree) :
    let F := gpwImp A A
    GpwChkR gpbAx .leaf (gbpDemandD A) (gpwImp F F) (gbpDemandD A).size := by
  exact gbpClosed_R_size (.mp (.mp (.s .leaf _ _ _) (gbpDemandB_native A))
    (gbpIProof_checked (gpwImp A A)))

theorem gbpDemand_D (A f x : Tree) :
    gbpDemandReach (gpwPMP (gpwPMP (gbpDemandD A) f) x) (gpwPMP f (gpwPMP f x)) := by
  let F := gpwImp A A
  have h1 := gbpDemandReach_left
    (gbpDemandReach_one (.s F F F (gbpDemandB A) (gbpIProof F) f)) x
  have h2 := gbpDemandReach_left (gbpDemandReach_right (gpwPMP (gbpDemandB A) f)
    (gbpDemand_I F f)) x
  exact gbpDemandReach_trans (gbpDemandReach_trans h1 h2) (gbpDemand_B A f f x)

def gbpDemandIter (f : Tree) : Nat → Tree → Tree
  | 0, r => r
  | n + 1, r => gpwPMP f (gbpDemandIter f n r)

theorem gbpDemandIter_size (f r : Tree) (n : Nat) :
    (gbpDemandIter f n r).size = n * (f.size + 5) + r.size := by
  induction n with
  | zero => simp only [gbpDemandIter, Nat.zero_mul, Nat.zero_add]
  | succ n ih => rw [gbpDemandIter, gbpPMP_size, ih, Nat.succ_mul]; omega

theorem gbpDemandIter_add (f r : Tree) (n m : Nat) :
    gbpDemandIter f (n + m) r = gbpDemandIter f n (gbpDemandIter f m r) := by
  induction n with
  | zero => simp only [Nat.zero_add, gbpDemandIter]
  | succ n ih => simp only [Nat.succ_add, gbpDemandIter, ih]

theorem gbpDemandIter_reach (f : Tree) (n : Nat) {r s : Tree}
    (h : gbpDemandReach r s) :
    gbpDemandReach (gbpDemandIter f n r) (gbpDemandIter f n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact gbpDemandReach_right f ih

theorem gbpDemandIter_native {f r A : Tree}
    (hf : GpwChkR gpbAx .leaf f (gpwImp A A) f.size)
    (hr : GpwChkR gpbAx .leaf r A r.size) (n : Nat) :
    GpwChkR gpbAx .leaf (gbpDemandIter f n r) A (gbpDemandIter f n r).size := by
  induction n with
  | zero => exact hr
  | succ n ih => exact gbpClosed_R_size (.mp hf ih)

theorem gbpDemandIter_nf {f r : Tree} (hf : gbpDemandNeutralNF f)
    (hr : gbpDemandNF r) (n : Nat) : gbpDemandNF (gbpDemandIter f n r) := by
  induction n with
  | zero => exact hr
  | succ n ih => exact .neutral (.app hf ih)

/-- A linear source gives 2^n genuinely repeated opaque applications. -/
theorem gbpDemand_double_iter (A f : Tree) (n : Nat) : ∀ r,
    gbpDemandReach (gpwPMP (gbpDemandIter (gbpDemandD A) n f) r)
      (gbpDemandIter f (2 ^ n) r) := by
  induction n with
  | zero => intro r; exact gbpDemandReach_refl _
  | succ n ih =>
    intro r
    have h1 := gbpDemand_D A (gbpDemandIter (gbpDemandD A) n f) r
    have h2 := ih (gpwPMP (gbpDemandIter (gbpDemandD A) n f) r)
    have h3 := gbpDemandIter_reach f (2 ^ n) (ih r)
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
    change gbpDemandReach
      (gpwPMP (gpwPMP (gbpDemandD A) (gbpDemandIter (gbpDemandD A) n f)) r)
      (gbpDemandIter f (2 ^ (n + 1)) r)
    rw [hp, gbpDemandIter_add]
    exact gbpDemandReach_trans (gbpDemandReach_trans h1 h2) h3

theorem gbpDemand_square_le_pow {n : Nat} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => decide
  | succ m ih =>
    have h3 : 3 ≤ 4 + m := by omega
    have hl := Nat.mul_le_mul_left (4 + m) h3
    have hbase : 2 * (4 + m) + 1 ≤ (4 + m) * (4 + m) := by
      simp only [Nat.mul_succ] at hl
      omega
    have hp := Nat.mul_le_mul_left 2 (ih (by omega))
    have he : 4 + (m + 1) = (4 + m) + 1 := by omega
    rw [he, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- Elementary explicit growth, avoiding an asymptotic assumption. -/
theorem gbpDemand_pow_beats_affine (a b : Nat) : ∃ n, a * n + b < 2 ^ n := by
  let n := 2 * (a + b + 4)
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hb : b ≤ b * n := by
    have h := Nat.mul_le_mul_left b (show 1 ≤ n by omega)
    simpa only [Nat.mul_one] using h
  refine ⟨n, Nat.lt_of_lt_of_le ?_ (gbpDemand_square_le_pow hn)⟩
  calc
    a * n + b ≤ a * n + b * n := Nat.add_le_add_left hb _
    _ ≤ (a + b + 1) * n := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    _ < n * n := Nat.mul_lt_mul_of_pos_right (by dsimp [n]; omega) (by omega)

/-- A uniform linear bound on the normalized *supplying witness* is false
even for one fixed literal R1 query. Both source and expanded proof are
accepted by the original checker. A different cheap box proof still exists.
The quantifiers do not claim an all-proof lower bound. -/
theorem gbpDemand_R1_no_linear_witness_bound (C N : Nat) :
    ∃ t normalized q u copied discarded sourceArg,
      let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      let a := gpwPAx u (.stem (.stem (.fork (gpwN 5) φ)))
      t = gpwPMP a sourceArg ∧
      gpwChk gpbAx .leaf sourceArg = some (gpwBx 5 φ, sourceArg.size) ∧
      gpwChk gpbAx .leaf t = some
        (gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt, t.size) ∧
      gbpDemandSteps t normalized copied discarded ∧ gbpDemandNF normalized ∧
      normalized = gpwPMP a q ∧
      gpwChk gpbAx .leaf q = some (gpwBx 5 φ, q.size) ∧
      gbpRelevantEval normalized gpwSearchT (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt ∧
      C * (t.size + 5) + N < q.size := by
  let φ := gpwImp .leaf (gpwImp .leaf .leaf)
  let A := gpwBx 5 φ
  let r := gpwPNec (gpwN 5) (gpwPK .leaf .leaf)
  let f := gpwPBc (gpwN 5) (Tree.num 1) (.fork .leaf φ) .leaf
    (Tree.num 1) (.fork .leaf φ) .leaf
  have hr : GpwChkR gpbAx .leaf r A r.size := gbpClosed_R_size
    (.nec (.k .leaf .leaf .leaf) (by simp only [gpwVal_N]; decide))
  have hv : Tree.ap (gpwFuel (Tree.num 1)) (.fork .leaf φ) .leaf = some φ := by
    rw [gpwFuel_num]
    exact gpvAp_K1 _ _
  have hf : GpwChkR gpbAx .leaf f (gpwImp A A) f.size := gbpClosed_R_size (.bc hv hv)
  obtain ⟨m, _, hm⟩ := gpbRun1 gpwSearchT (.fork (gpwN 5) φ)
  let u := Tree.num m
  let a := gpwPAx u (.stem (.stem (.fork (gpwN 5) φ)))
  have ha : GpwChkR gpbAx .leaf a (gfbR1 gpwSearchT gpbAx (gpwN 5) φ) a.size := by
    apply gbpClosed_R_size
    apply GpwChkR.ax
    rw [gpwFuel_num]
    exact hm.ap
  obtain ⟨n, hn⟩ := gbpDemand_pow_beats_affine (C * ((gbpDemandD A).size + 5))
    (C * (a.size + f.size + r.size + 15) + N)
  let source := gpwPMP (gbpDemandIter (gbpDemandD A) n f) r
  let q := gbpDemandIter f (2 ^ n) r
  let t := gpwPMP a source
  have hsource : GpwChkR gpbAx .leaf source A source.size := gbpClosed_R_size
    (.mp (gbpDemandIter_native (gbpDemandD_native A) hf n) hr)
  have hq : GpwChkR gpbAx .leaf q A q.size := gbpDemandIter_native hf hr _
  obtain ⟨copied, discarded, hsteps⟩ := gbpDemand_double_iter A f n r
  have hnf : gbpDemandNF q := gbpDemandIter_nf (.atom (.bc _ _ _ _ _ _ _)) (.neutral (.atom (.nec _ _))) _
  have hqsize := gbpDemandIter_size f r (2 ^ n)
  have htsize : t.size + 5 = a.size + f.size + r.size + 15 + n * ((gbpDemandD A).size + 5) := by
    simp only [t, source, gbpPMP_size, gbpDemandIter_size]
    omega
  have hprice : C * (t.size + 5) + N < q.size := by
    have he : C * (t.size + 5) + N =
        C * ((gbpDemandD A).size + 5) * n +
          (C * (a.size + f.size + r.size + 15) + N) := by
      rw [htsize, Nat.mul_add]
      ac_rfl
    have hp : 2 ^ n ≤ q.size := by
      have h := Nat.mul_le_mul_left (2 ^ n) (show 1 ≤ f.size + 5 by omega)
      rw [Nat.mul_one] at h
      dsimp only [q]
      rw [gbpDemandIter_size]
      omega
    omega
  exact ⟨t, gpwPMP a q, q, u, copied, discarded, source, rfl, gpwChk_of_R hsource,
    gbpClosed_checked (.mp ha hsource), gbpDemandSteps_right a hsteps,
    .neutral (.app (.atom (.ax _ _)) hnf), rfl, gpwChk_of_R hq, .r1 ha hq, hprice⟩

end Gat
end TreeCalculus

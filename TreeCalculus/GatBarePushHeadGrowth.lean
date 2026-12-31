/-
# Selective head demand can amplify a supplying witness

This separate continuation is NOT imported by the frozen DemandFragment
target. Precomposition is implemented by original typed K/S/MP. Doubling
it before the literal R1 head is exposed forces head demand to construct
a large argument, even though demand never normalizes inside that final
boxed argument. This differs from merely padding an already exposed R1.

The conclusion concerns this actual selective supplying witness. The
fixed box still has a cheap original necessitation proof, so this is not
a lower bound on all proofs, a counterexample to affordable extraction
by another method, or a counterexample to the original diagonal target.
The construction uses the existing modal laws.
-/
import TreeCalculus.GatBarePushDemandSelective

namespace TreeCalculus
namespace Gat

def gbpHeadReach (p q : Tree) : Prop := ∃ a b, gbpHeadSteps p q a b

theorem gbpHeadReach_refl (p : Tree) : gbpHeadReach p p := ⟨0, 0, .refl p⟩

theorem gbpHeadReach_one {p q : Tree} {a b : Nat} (h : gbpHeadStep p q a b) :
    gbpHeadReach p q := ⟨a, b, .one h⟩

theorem gbpHeadReach_trans {p q r : Tree} (h1 : gbpHeadReach p q)
    (h2 : gbpHeadReach q r) : gbpHeadReach p r := by
  obtain ⟨a, b, h1⟩ := h1
  obtain ⟨c, d, h2⟩ := h2
  exact ⟨a + c, b + d, .trans h1 h2⟩

theorem gbpHeadReach_left {p q : Tree} (h : gbpHeadReach p q) (r : Tree) :
    gbpHeadReach (gpwPMP p r) (gpwPMP q r) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, gbpHeadSteps_left h r⟩

theorem gbpHead_I (A p : Tree) : gbpHeadReach (gpwPMP (gbpIProof A) p) p :=
  gbpHeadReach_trans
    (gbpHeadReach_one (.s A (gpwImp A A) A (gpwPK A (gpwImp A A)) (gpwPK A A) p))
    (gbpHeadReach_one (.k A (gpwImp A A) p (gpwPMP (gpwPK A A) p)))

/-- Heterogeneous original typed B; no composition axiom is added. -/
def gbpHeadB (X Y Z : Tree) : Tree :=
  let F := gpwImp Y Z
  let H := gpwImp X F
  let J := gpwImp (gpwImp X Y) (gpwImp X Z)
  gpwPMP (gpwPMP (gpwPS F H J)
    (gpwPMP (gpwPK (gpwSAx X Y Z) F) (gpwPS X Y Z))) (gpwPK F X)

theorem gbpHeadB_native (X Y Z : Tree) :
    GpwChkR gpbAx .leaf (gbpHeadB X Y Z)
      (gpwImp (gpwImp Y Z) (gpwImp (gpwImp X Y) (gpwImp X Z)))
      (gbpHeadB X Y Z).size := by
  exact gbpClosed_R_size (.mp (.mp (.s .leaf _ _ _)
    (.mp (.k .leaf _ _) (.s .leaf X Y Z))) (.k .leaf _ _))

theorem gbpHead_B (X Y Z f g x : Tree) :
    gbpHeadReach (gpwPMP (gpwPMP (gpwPMP (gbpHeadB X Y Z) f) g) x)
      (gpwPMP f (gpwPMP g x)) := by
  let F := gpwImp Y Z
  let H := gpwImp X F
  let J := gpwImp (gpwImp X Y) (gpwImp X Z)
  let p := gpwPMP (gpwPK (gpwSAx X Y Z) F) (gpwPS X Y Z)
  let q := gpwPK F X
  have h1 := gbpHeadReach_left (gbpHeadReach_left
    (gbpHeadReach_one (.s F H J p q f)) g) x
  have h2 := gbpHeadReach_left (gbpHeadReach_left (gbpHeadReach_left
    (gbpHeadReach_one (.k (gpwSAx X Y Z) F (gpwPS X Y Z) f)) (gpwPMP q f)) g) x
  have h3 := gbpHeadReach_one (.s X Y Z (gpwPMP q f) g x)
  have h4 := gbpHeadReach_left (gbpHeadReach_one (.k F X f x)) (gpwPMP g x)
  exact gbpHeadReach_trans (gbpHeadReach_trans (gbpHeadReach_trans h1 h2) h3) h4

/-- This operator maps g to g precomposed with b. The final argument
contains genuine checked K syntax; no reduction under g is performed. -/
def gbpHeadPrecompose (A E b : Tree) : Tree :=
  let G := gpwImp A E
  let H := gpwImp A A
  gpwPMP (gpwPMP (gpwPS G H G) (gbpHeadB A A E))
    (gpwPMP (gpwPK H G) b)

theorem gbpHeadPrecompose_native {A E b : Tree}
    (hb : GpwChkR gpbAx .leaf b (gpwImp A A) b.size) :
    let G := gpwImp A E
    GpwChkR gpbAx .leaf (gbpHeadPrecompose A E b)
      (gpwImp G G) (gbpHeadPrecompose A E b).size := by
  exact gbpClosed_R_size (.mp (.mp (.s .leaf _ _ _) (gbpHeadB_native A A E))
    (.mp (.k .leaf _ _) hb))

/-- A raw proof-code action with a proved proof-tree size increase. It is
independent of formula validity, budgets and the diagonal endpoint. -/
def gbpHeadInflates (d : Tree) (m : Nat) : Prop :=
  ∀ h x, ∃ q, gbpHeadReach (gpwPMP (gpwPMP d h) x) (gpwPMP h q) ∧
    x.size + m ≤ q.size

theorem gbpHeadPrecompose_inflates (A E b : Tree) :
    gbpHeadInflates (gbpHeadPrecompose A E b) 1 := by
  intro h x
  let G := gpwImp A E
  let H := gpwImp A A
  let k := gpwPMP (gpwPK H G) b
  let q := gpwPMP (gpwPMP k h) x
  have h1 := gbpHeadReach_left
    (gbpHeadReach_one (.s G H G (gbpHeadB A A E) k h)) x
  have h2 := gbpHead_B A A E h (gpwPMP k h) x
  refine ⟨q, gbpHeadReach_trans h1 h2, ?_⟩
  simp only [q, k, gbpPMP_size]
  omega

/-- Doubling increases the actual argument charge twice. In particular
the I plumbing is reduced only when it becomes the head of the call. -/
theorem gbpHeadInflates_double (G : Tree) {d : Tree} {m : Nat}
    (hd : gbpHeadInflates d m) :
    gbpHeadInflates (gpwPMP (gbpDemandD G) d) (m + m) := by
  intro h x
  let F := gpwImp G G
  let h' := gpwPMP (gpwPMP (gbpIProof F) d) h
  have h1 := gbpHeadReach_left (gbpHeadReach_left
    (gbpHeadReach_one (.s F F F (gbpDemandB G) (gbpIProof F) d)) h) x
  have h2 := gbpHeadReach_left
    (gbpHead_B G G G d (gpwPMP (gbpIProof F) d) h) x
  obtain ⟨q1, h3, hs1⟩ := hd h' x
  have h4 := gbpHeadReach_left (gbpHeadReach_left (gbpHead_I F d) h) q1
  obtain ⟨q2, h5, hs2⟩ := hd h q1
  refine ⟨q2, gbpHeadReach_trans (gbpHeadReach_trans (gbpHeadReach_trans
    (gbpHeadReach_trans h1 h2) h3) h4) h5, ?_⟩
  omega

theorem gbpHeadInflates_iter (G d : Tree) (hd : gbpHeadInflates d 1) (n : Nat) :
    gbpHeadInflates (gbpDemandIter (gbpDemandD G) n d) (2 ^ n) := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    simpa only [gbpDemandIter, Nat.pow_succ, Nat.mul_two] using gbpHeadInflates_double G ih

/-- A literal selective supplying witness defeats every uniform linear
bound on THIS extracted native argument. This is not an all-proof lower
bound: the same fixed box already has a cheap necessitation proof. -/
theorem gbpHead_R1_no_linear_supplied_bound (C N : Nat) :
    ∃ t q u copied discarded,
      let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      let a := gpwPAx u (.stem (.stem (.fork (gpwN 5) φ)))
      gpwChk gpbAx .leaf t = some
        (gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt, t.size) ∧
      gbpHeadSteps t (gpwPMP a q) copied discarded ∧
      gbpPositiveNormalize t (gpwPMP a q) gpwSearchT
        (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt copied discarded ∧
      gpwChk gpbAx .leaf q = some (gpwBx 5 φ, q.size) ∧
      C * (t.size + 5) + N < q.size ∧
      (gpwPMP a q).size + 5 + discarded = t.size + 5 + copied := by
  let φ := gpwImp .leaf (gpwImp .leaf .leaf)
  let A := gpwBx 5 φ
  let E := gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt
  let G := gpwImp A E
  let r := gpwPNec (gpwN 5) (gpwPK .leaf .leaf)
  let b := gpwPBc (gpwN 5) (Tree.num 1) (.fork .leaf φ) .leaf
    (Tree.num 1) (.fork .leaf φ) .leaf
  have hr : GpwChkR gpbAx .leaf r A r.size := gbpClosed_R_size
    (.nec (.k .leaf .leaf .leaf) (by simp only [gpwVal_N]; decide))
  have hv : Tree.ap (gpwFuel (Tree.num 1)) (.fork .leaf φ) .leaf = some φ := by
    rw [gpwFuel_num]
    exact gpvAp_K1 _ _
  have hb : GpwChkR gpbAx .leaf b (gpwImp A A) b.size := gbpClosed_R_size (.bc hv hv)
  obtain ⟨m, _, hm⟩ := gpbRun1 gpwSearchT (.fork (gpwN 5) φ)
  let u := Tree.num m
  let a := gpwPAx u (.stem (.stem (.fork (gpwN 5) φ)))
  have ha : GpwChkR gpbAx .leaf a G a.size := by
    apply gbpClosed_R_size
    apply GpwChkR.ax
    rw [gpwFuel_num]
    exact hm.ap
  let d := gbpHeadPrecompose A E b
  have hd : GpwChkR gpbAx .leaf d (gpwImp G G) d.size := gbpHeadPrecompose_native hb
  obtain ⟨n, hn⟩ := gbpDemand_pow_beats_affine (C * ((gbpDemandD G).size + 5))
    (C * (d.size + a.size + r.size + 15) + N)
  let dn := gbpDemandIter (gbpDemandD G) n d
  let t := gpwPMP (gpwPMP dn a) r
  have hdn : GpwChkR gpbAx .leaf dn (gpwImp G G) dn.size :=
    gbpDemandIter_native (gbpDemandD_native G) hd n
  have ht : GpwChkR gpbAx .leaf t E t.size := gbpClosed_R_size (.mp (.mp hdn ha) hr)
  obtain ⟨q, ⟨copied, discarded, hhead⟩, hlarge⟩ :=
    gbpHeadInflates_iter G d (gbpHeadPrecompose_inflates A E b) n a r
  obtain ⟨c, hc⟩ := gbpDemandSteps_native (gbpHeadSteps_erase hhead) ht
  obtain ⟨hq, _, _⟩ := gbpStored_mp_premise (gbpClosed_checked hc) (.refl _)
    (gpwChk_of_R ha)
  have hrel : gbpRelevantEval (gpwPMP a q) gpwSearchT
      (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt := .r1 ha (gpwChk_iff.1 hq)
  have hpositive : gbpPositiveNormalize t (gpwPMP a q) gpwSearchT
      (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt copied discarded :=
    .leaf hhead hrel (by intro _ _ _ _ _ _ _ he; unfold a at he; cases he)
  have htsize : t.size + 5 = n * ((gbpDemandD G).size + 5) +
      (d.size + a.size + r.size + 15) := by
    simp only [t, dn, gbpPMP_size, gbpDemandIter_size]
    omega
  have hprice : C * (t.size + 5) + N < q.size := by
    have he : C * (t.size + 5) + N = C * ((gbpDemandD G).size + 5) * n +
        (C * (d.size + a.size + r.size + 15) + N) := by
      rw [htsize, Nat.mul_add]
      ac_rfl
    omega
  exact ⟨t, q, u, copied, discarded, gpwChk_of_R ht, hhead, hpositive, hq,
    hprice, gbpDemandSteps_mass (gbpHeadSteps_erase hhead)⟩

end Gat
end TreeCalculus

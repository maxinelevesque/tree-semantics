/-
# Paid stored MP descent and literal reconstruction counterroutes

An argument that is actually stored next to its function at an MP node
has a strict, exactly paid source-size bound. That statement does not
extend merely from occurrence of an axiom on an MP path. The examples
below keep the original checker: K can discard an R1 with an impossible
premise, and S can duplicate a primitive run certificate. The latter
expansion can exceed the source grade by any prescribed additive amount.

Not proved here. The expansion examples refute a witness-level
size-preserving reconstruction step, not a lower bound on every proof of
the same formula. They do not refute the original diagonal conjecture.
Stored MP-spine descent is a structural case, not yet a full theorem
about arbitrary higher-order MP. All this new source is unbuilt.
-/
import TreeCalculus.GatBarePushSupplied

namespace TreeCalculus
namespace Gat

theorem gbpPMP_size (p q : Tree) : (gpwPMP p q).size = p.size + q.size + 5 := by
  simp only [gpwPMP, Tree.size]
  omega

theorem gbpClosed_R_size {p s : Tree} {c : Nat}
    (h : GpwChkR gpbAx .leaf p s c) : GpwChkR gpbAx .leaf p s p.size := by
  simpa only [gpwR_size h rfl] using h

theorem gbpClosed_checked {p s : Tree} {c : Nat}
    (h : GpwChkR gpbAx .leaf p s c) :
    gpwChk gpbAx .leaf p = some (s, p.size) :=
  gpwChk_of_R (gbpClosed_R_size h)

/-- Actual stored application gives a certificate of the exact antecedent
and charges both its function certificate and the MP node. The function
can be any original checked implication, including a literal R1 or R3. -/
theorem gbpStored_mp_premise {t a q A B s : Tree} {c : Nat}
    (ht : gpwChk gpbAx .leaf t = some (s, c))
    (huse : gbpAt (gpwPMP a q) t)
    (ha : gpwChk gpbAx .leaf a = some (gpwImp A B, a.size)) :
    gpwChk gpbAx .leaf q = some (A, q.size) ∧
      a.size + q.size + 5 ≤ c ∧ q.size < c := by
  obtain ⟨D, d, hd⟩ := gbpAt_accepted huse (gpwChk_iff.1 ht)
  cases hd with
  | mp hf hq =>
    have he := (gpwChk_of_R hf).symm.trans ha
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    have hformula := he.1
    simp only [gpwImp, Tree.fork.injEq, true_and] at hformula
    obtain ⟨rfl, rfl⟩ := hformula
    have hs := gbpAt_size huse
    have hc := gpwR_size (gpwChk_iff.1 ht) rfl
    simp only [gpwPMP, Tree.size] at hs
    exact ⟨gbpClosed_checked hq, by omega, by omega⟩

/-- Arguments are listed in reverse application order. This relation
describes actual stored MP nodes; it does not perform normalization. -/
inductive gbpMPSpine (head : Tree) : Tree → List Tree → Prop where
  | nil : gbpMPSpine head head []
  | app {p : Tree} {qs : List Tree} : gbpMPSpine head p qs →
      (q : Tree) → gbpMPSpine head (gpwPMP p q) (q :: qs)

theorem gbpMPSpine_size {head p : Tree} {qs : List Tree}
    (h : gbpMPSpine head p qs) :
    p.size = head.size + (qs.map Tree.size).sum + 5 * qs.length := by
  induction h with
  | nil => simp
  | app h q ih =>
    simp only [gpwPMP, Tree.size, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem gbpMPSpine_head {head p : Tree} {qs : List Tree}
    (h : gbpMPSpine head p qs) : gbpAt head p := by
  induction h with
  | nil => exact .refl _
  | app _ _ ih => exact .left ih

theorem gbpMPSpine_argument {head p q : Tree} {qs : List Tree}
    (h : gbpMPSpine head p qs) (hq : q ∈ qs) :
    gbpAt q p ∧ q.size + 5 ≤ p.size := by
  revert hq
  induction h with
  | nil => intro hq; simp at hq
  | @app p qs h r ih =>
    intro hq
    rcases List.mem_cons.1 hq with he | he
    · subst q
      exact ⟨.right (.refl _), by simp only [gpwPMP, Tree.size]; omega⟩
    · obtain ⟨hp, hs⟩ := ih he
      exact ⟨.left hp, by simp only [gpwPMP, Tree.size]; omega⟩

/-- Every stored spine argument is a native cheaper proof. Its formula
is whatever the original checker actually returns; no formula-size
descent or syntactic subformula assertion is substituted. -/
theorem gbpMPSpine_argument_checked {head p q s : Tree} {qs : List Tree} {c : Nat}
    (h : gbpMPSpine head p qs)
    (hc : gpwChk gpbAx .leaf p = some (s, c)) (hq : q ∈ qs) :
    ∃ A, gpwChk gpbAx .leaf q = some (A, q.size) ∧ q.size < c := by
  obtain ⟨hp, hs⟩ := gbpMPSpine_argument h hq
  obtain ⟨A, a, ha⟩ := gbpAt_accepted hp (gpwChk_iff.1 hc)
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  exact ⟨A, gbpClosed_checked ha, by omega⟩

/-- Exact price of the S reconstruction with all three native arguments.
The right side contains two physical copies of r, as the old checker
requires, and therefore cannot be charged as one stored DAG node. -/
theorem gbpS_reconstruction {A B C p q r : Tree}
    (hp : GpwChkR gpbAx .leaf p (gpwImp A (gpwImp B C)) p.size)
    (hq : GpwChkR gpbAx .leaf q (gpwImp A B) q.size)
    (hr : GpwChkR gpbAx .leaf r A r.size) :
    let src := gpwPMP (gpwPMP (gpwPMP (gpwPS A B C) p) q) r
    let dst := gpwPMP (gpwPMP p r) (gpwPMP q r)
    gpwChk gpbAx .leaf src = some (C, src.size) ∧
      gpwChk gpbAx .leaf dst = some (C, dst.size) ∧
      src.size + r.size = dst.size + (gpwPS A B C).size := by
  refine ⟨gbpClosed_checked (.mp (.mp (.mp (.s .leaf A B C) hp) hq) hr),
    gbpClosed_checked (.mp (.mp hp hr) (.mp hq hr)), ?_⟩
  simp only [gbpPMP_size]
  omega

def gbpIProof (A : Tree) : Tree :=
  gpwPMP (gpwPMP (gpwPS A (gpwImp A A) A) (gpwPK A (gpwImp A A))) (gpwPK A A)

theorem gbpIProof_checked (A : Tree) :
    GpwChkR gpbAx .leaf (gbpIProof A) (gpwImp A A) (gbpIProof A).size := by
  exact gbpClosed_R_size (.mp (.mp (.s .leaf A (gpwImp A A) A)
    (.k .leaf A (gpwImp A A))) (.k .leaf A A))

theorem gbpIProof_size (A : Tree) : (gbpIProof A).size = 9 * A.size + 27 := by
  simp only [gbpIProof, gpwPMP, gpwPS, gpwPK, gpwImp, Tree.size]
  omega

/-- A fully literal small instance: the original source has grade 156,
while one S reconstruction gives a native certificate of grade 172.
This uses only original K/S/MP, so no axiom fuel is implicit. -/
theorem gbpS_growth_literal :
    let A := gpwImp .leaf .leaf
    let p := gpwPK A A
    let q := gbpIProof A
    let r := gbpIProof .leaf
    let src := gpwPMP (gpwPMP (gpwPMP (gpwPS A A A) p) q) r
    let dst := gpwPMP (gpwPMP p r) (gpwPMP q r)
    gpwChk gpbAx .leaf src = some (A, 156) ∧ src.size = 156 ∧
      gpwChk gpbAx .leaf dst = some (A, 172) ∧ dst.size = 172 := by
  decide +kernel

/-- Even an accepted reflection on an MP path need not have a supplied
premise: this stored R1 asks for a box of bottom and is discarded by K.
The final theorem is an actual positive DB execution, not a false atom. -/
theorem gbpUnused_R1 (k : Nat) :
    ∃ t u, let a := gpwPAx u (.stem (.stem (.fork (gpwN k) .leaf)))
      gpwChk gpbAx .leaf t = some (gpwEv gfbDB gfbDB Tree.ff, t.size) ∧
      gbpAt a t ∧ gpwChk gpbAx .leaf a =
        some (gfbR1 gpwSearchT gpbAx (gpwN k) .leaf, a.size) ∧
      (∀ p c, gpwChk gpbAx .leaf p ≠ some (gpwBx k .leaf, c)) := by
  obtain ⟨n, _, hn⟩ := gpbRun1 gpwSearchT (.fork (gpwN k) .leaf)
  let u := Tree.num n
  let a := gpwPAx u (.stem (.stem (.fork (gpwN k) .leaf)))
  let A := gpwEv gfbDB gfbDB Tree.ff
  let R := gfbR1 gpwSearchT gpbAx (gpwN k) .leaf
  let r := gpwPRun (Tree.num 1) gfbDB gfbDB
  have hax : Tree.ap (gpwFuel u) gpbAx (.stem (.stem (.fork (gpwN k) .leaf))) =
      some R := by
    rw [gpwFuel_num]
    exact hn.ap
  have ha : GpwChkR gpbAx .leaf a R a.size := gbpClosed_R_size (.ax hax)
  have hv : Tree.ap (gpwFuel (Tree.num 1)) gfbDB gfbDB = some Tree.ff := by
    rw [gpwFuel_num]
    exact gpvAp_K1 _ _
  have hr : GpwChkR gpbAx .leaf r A r.size := gbpClosed_R_size (.run hv)
  let t := gpwPMP (gpwPMP (gpwPK A R) r) a
  refine ⟨t, u, gbpClosed_checked (.mp (.mp (.k .leaf A R) hr) ha),
    gbpAt.right (.refl _), gpwChk_of_R ha, ?_⟩
  intro p c hc
  have hp := gpwQ_true.1 (gpwSound gpbAx_true (gpwChk_iff.1 hc) rfl)
  rw [gpwVal_N] at hp
  exact gpbConsistent k hp

/-- A fixed actual R2 with its first two evaluation premises equal. -/
def gbpDupAtom : Tree := gpwEv .leaf .leaf (.stem .leaf)

def gbpDupTail : Tree :=
  gpwImp (gpwEv (.stem .leaf) (.stem .leaf) (.fork .leaf (.stem .leaf)))
    (gpwEv (.fork (.stem .leaf) .leaf) .leaf (.fork .leaf (.stem .leaf)))

def gbpDupPayload : Tree :=
  .fork (.fork .leaf .leaf)
    (.fork .leaf (.fork (.stem .leaf) (.fork (.stem .leaf) (.fork .leaf (.stem .leaf)))))

/-- Arbitrarily large additive reconstruction growth with a primitive R2
head and primitive run leaves in the result. The two run copies are real
stored nodes, not an artifact of leaving an I redex unreduced. This does
not rule out a different cheaper certificate for the resulting formula. -/
theorem gbpR2_reconstruction_growth (N : Nat) :
    ∃ u m, let a := gpwPAx u gbpDupPayload
      let r := gpwPRun (Tree.num (m + 1)) .leaf .leaf
      let src := gpwPMP (gpwPMP (gpwPMP
        (gpwPS gbpDupAtom gbpDupAtom gbpDupTail) a) (gbpIProof gbpDupAtom)) r
      let dst := gpwPMP (gpwPMP a r) r
      gpwChk gpbAx .leaf src = some (gbpDupTail, src.size) ∧
        gpwChk gpbAx .leaf dst = some (gbpDupTail, dst.size) ∧
        gbpRebuild src dst gbpDupTail ∧
        N + src.size < dst.size := by
  obtain ⟨n, _, hn⟩ := gpbRun2 gpwSearchT .leaf .leaf
    (.fork .leaf (.fork (.stem .leaf) (.fork (.stem .leaf) (.fork .leaf (.stem .leaf)))))
  let u := Tree.num n
  let a := gpwPAx u gbpDupPayload
  let m := N + (gpwPS gbpDupAtom gbpDupAtom gbpDupTail).size + (gbpIProof gbpDupAtom).size
  let r := gpwPRun (Tree.num (m + 1)) .leaf .leaf
  have hax : Tree.ap (gpwFuel u) gpbAx gbpDupPayload =
      some (gpwImp gbpDupAtom (gpwImp gbpDupAtom gbpDupTail)) := by
    rw [gpwFuel_num]
    exact hn.ap
  have ha : GpwChkR gpbAx .leaf a
      (gpwImp gbpDupAtom (gpwImp gbpDupAtom gbpDupTail)) a.size :=
    gbpClosed_R_size (.ax hax)
  have hv : Tree.ap (gpwFuel (Tree.num (m + 1))) .leaf .leaf = some (.stem .leaf) := by
    rw [gpwFuel_num]
    simp only [Tree.ap]
  have hr : GpwChkR gpbAx .leaf r gbpDupAtom r.size := gbpClosed_R_size (.run hv)
  refine ⟨u, m,
    gbpClosed_checked (.mp (.mp (.mp (.s .leaf gbpDupAtom gbpDupAtom gbpDupTail) ha)
      (gbpIProof_checked gbpDupAtom)) hr),
    gbpClosed_checked (.mp (.mp ha hr) hr),
    gbpRebuild.mp
      (.mp (.source (.left (.left (.right (.refl _)))) ha)
        (.source (.right (.refl _)) hr))
      (.source (.right (.refl _)) hr), ?_⟩
  change N + (gpwPMP (gpwPMP (gpwPMP
    (gpwPS gbpDupAtom gbpDupAtom gbpDupTail) a) (gbpIProof gbpDupAtom)) r).size <
      (gpwPMP (gpwPMP a r) r).size
  have hs : r.size = m + 11 := by simp only [r, gpwPRun, Tree.size, gpwNum_size]; omega
  have hprice : (gpwPMP (gpwPMP (gpwPMP
      (gpwPS gbpDupAtom gbpDupAtom gbpDupTail) a) (gbpIProof gbpDupAtom)) r).size + r.size =
      (gpwPMP (gpwPMP a r) r).size +
        (gpwPS gbpDupAtom gbpDupAtom gbpDupTail).size + (gbpIProof gbpDupAtom).size + 5 := by
    simp only [gbpPMP_size]
    omega
  dsimp only [m] at hs
  omega

end Gat
end TreeCalculus

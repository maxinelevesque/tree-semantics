/-
# A serialized fixed-shape shared proof checker

The new instructions cache one prefix and name its uses by their opcode.
`reuse` stores p and q once and performs q p (nec p). `tail` stores p12
and the diagonal-backwards witness once. Their fixed references are part
of the opcode, so there is no uncharged external proof table.

Old proofs retain their literal trees and old cost. New proofs have their
own bounded provability and truth. In particular, accepting an old seal
here does not identify new boxes with frozen-old boxes.

**`grc14DagTreeCheck_sound`** and **`grc14DagTreeCheck_complete`** connect
the total serialized-tree checker with the finite certificate rules.

Not proved here. This is a new checker, not an expansion-cost-preserving
translation to the old checker. No compiled tree-calculus implementation,
runtime bound, or general-purpose arbitrary-reference DAG calculus is claimed.
-/
import TreeCalculus.GatRefusalCheapCtx

namespace TreeCalculus
namespace Gat

/-- Finite syntax; old witnesses are leaves of the new certificate grammar. -/
inductive grc14Dag where
  | old (t : Tree)
  | mp (p q : grc14Dag)
  | nec (kN : Tree) (p : grc14Dag)
  | reuse (kN : Tree) (p q : grc14Dag)
  | seal (kN : Tree) (q : grc14Dag)
  | tail (kN : Tree) (p q : grc14Dag)
  deriving DecidableEq

/-- Every field is serialized. Fixed opcodes encode the cache references. -/
def grc14DagCode : grc14Dag → Tree
  | .old t => t
  | .mp p q => .stem (.fork (Tree.num 1) (.fork (grc14DagCode p) (grc14DagCode q)))
  | .nec kN p => .stem (.fork (Tree.num 3) (.fork kN (grc14DagCode p)))
  | .reuse kN p q => .stem (.fork (Tree.num 2) (.fork kN
      (.fork (grc14DagCode p) (grc14DagCode q))))
  | .seal kN q => .stem (.fork (Tree.num 4) (.fork kN (grc14DagCode q)))
  | .tail kN p q => .stem (.fork (Tree.num 5) (.fork kN
      (.fork (grc14DagCode p) (grc14DagCode q))))

/-- Physical size, including formulas, old witnesses, grades and references. -/
def grc14DagSize (p : grc14Dag) : Nat := (grc14DagCode p).size

@[simp] theorem grc14DagSize_old (t : Tree) : grc14DagSize (.old t) = t.size := rfl
@[simp] theorem grc14DagSize_mp (p q : grc14Dag) :
    grc14DagSize (.mp p q) = grc14DagSize p + grc14DagSize q + 5 := by
  simp [grc14DagSize, grc14DagCode, Tree.num, Tree.size]; omega
@[simp] theorem grc14DagSize_nec (kN : Tree) (p : grc14Dag) :
    grc14DagSize (.nec kN p) = grc14DagSize p + kN.size + 7 := by
  simp [grc14DagSize, grc14DagCode, Tree.num, Tree.size]; omega
@[simp] theorem grc14DagSize_reuse (kN : Tree) (p q : grc14Dag) :
    grc14DagSize (.reuse kN p q) = grc14DagSize p + grc14DagSize q + kN.size + 7 := by
  simp [grc14DagSize, grc14DagCode, Tree.num, Tree.size]; omega
@[simp] theorem grc14DagSize_seal (kN : Tree) (q : grc14Dag) :
    grc14DagSize (.seal kN q) = grc14DagSize q + kN.size + 8 := by
  simp [grc14DagSize, grc14DagCode, Tree.num, Tree.size]; omega
@[simp] theorem grc14DagSize_tail (kN : Tree) (p q : grc14Dag) :
    grc14DagSize (.tail kN p q) = grc14DagSize p + grc14DagSize q + kN.size + 10 := by
  simp [grc14DagSize, grc14DagCode, Tree.num, Tree.size]; omega

/-- The exact extra storage of the cached inner three-command block. -/
def grc14DagDelta (kN : Tree) (q : grc14Dag) : Nat := grc14DagSize q + kN.size + 7

/-- Accepted sentences. Every premise is finite syntactic checking. -/
inductive grc14DagR (Ax : Tree) : grc14Dag → Tree → Prop where
  | old {t s : Tree} {c : Nat} : GpwChkR Ax .leaf t s c → grc14DagR Ax (.old t) s
  | mp {p q : grc14Dag} {A B : Tree} : grc14DagR Ax p (gpwImp A B) →
      grc14DagR Ax q A → grc14DagR Ax (.mp p q) B
  | nec {p : grc14Dag} {kN s : Tree} : grc14DagR Ax p s →
      grc14DagSize p ≤ gpwVal kN → grc14DagR Ax (.nec kN p) (gpwQ kN s)
  | reuse {p q : grc14Dag} {kN lam psi : Tree} : grc14DagR Ax p lam →
      grc14DagR Ax q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) →
      grc14DagSize p ≤ gpwVal kN → grc14DagR Ax (.reuse kN p q) psi
  | seal {q : grc14Dag} {kN lam psi : Tree} :
      grc14DagR Ax q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) →
      grc14DagR Ax (.seal kN q)
        (gpwImp (gpwQ kN lam) (gpwBx (gpwVal kN + grc14DagDelta kN q) psi))
  | tail {p q : grc14Dag} {kN lam psi : Tree} :
      grc14DagR Ax p (gpwImp (gpwQ kN lam) psi) →
      grc14DagR Ax q (gpwImp (gpwImp (gpwQ kN lam) psi) lam) →
      grc14DagSize p + grc14DagSize q + 5 ≤ gpwVal kN →
      grc14DagR Ax (.tail kN p q) psi

/-- A finite implication parser, with no semantic oracle. -/
def grc14ImpView : Tree → Option (Tree × Tree)
  | .fork .leaf (.fork A B) => some (A, B)
  | _ => none

theorem grc14ImpView_inv {s A B : Tree} (h : grc14ImpView s = some (A, B)) :
    s = gpwImp A B := by
  match s, h with
  | .leaf, h | .stem _, h | .fork (.stem _) _, h | .fork (.fork _ _) _, h
  | .fork .leaf .leaf, h | .fork .leaf (.stem _), h => simp [grc14ImpView] at h
  | .fork .leaf (.fork X Y), h =>
    simp only [grc14ImpView, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- A total executable checker returning its rule derivation as erased data.
No proof-search, truth test or unbounded premise is invoked by the checker. -/
def grc14DagCheck (Ax : Tree) : (p : grc14Dag) → Option {s : Tree // grc14DagR Ax p s}
  | .old t =>
    match h : gpwChk Ax .leaf t with
    | none => none
    | some (s, c) => some ⟨s, .old (gpwR_of_chk Ax .leaf t s c h)⟩
  | .mp p q =>
    match grc14DagCheck Ax p, grc14DagCheck Ax q with
    | some hp, some hq =>
      match h : grc14ImpView hp.val with
      | none => none
      | some (A, B) =>
        if he : A = hq.val then
          some ⟨B, .mp (A := A) (by rw [← grc14ImpView_inv h]; exact hp.property)
            (by rw [he]; exact hq.property)⟩
        else none
    | _, _ => none
  | .nec kN p =>
    match grc14DagCheck Ax p with
    | none => none
    | some hp =>
      if hk : grc14DagSize p ≤ gpwVal kN then some ⟨gpwQ kN hp.val, .nec hp.property hk⟩
      else none
  | .reuse kN p q =>
    match grc14DagCheck Ax p, grc14DagCheck Ax q with
    | some hp, some hq =>
      match h1 : grc14ImpView hq.val with
      | none => none
      | some (lam, rest) =>
        match h2 : grc14ImpView rest with
        | none => none
        | some (box, psi) =>
          if he : lam = hp.val ∧ box = gpwQ kN lam ∧ grc14DagSize p ≤ gpwVal kN then
            some ⟨psi, .reuse (lam := lam) (by rw [he.1]; exact hp.property)
              (by rw [← he.2.1, ← grc14ImpView_inv h2, ← grc14ImpView_inv h1]
                  exact hq.property) he.2.2⟩
          else none
    | _, _ => none
  | .seal kN q =>
    match grc14DagCheck Ax q with
    | none => none
    | some hq =>
      match h1 : grc14ImpView hq.val with
      | none => none
      | some (lam, rest) =>
        match h2 : grc14ImpView rest with
        | none => none
        | some (box, psi) =>
          if he : box = gpwQ kN lam then
            some ⟨gpwImp (gpwQ kN lam) (gpwBx (gpwVal kN + grc14DagDelta kN q) psi),
              .seal (lam := lam) (by
                rw [← he, ← grc14ImpView_inv h2, ← grc14ImpView_inv h1]
                exact hq.property)⟩
          else none
  | .tail kN p q =>
    match grc14DagCheck Ax p, grc14DagCheck Ax q with
    | some hp, some hq =>
      match h1 : grc14ImpView hp.val with
      | none => none
      | some (box, psi) =>
        match h2 : grc14ImpView hq.val with
        | none => none
        | some (ante, lam) =>
          if he : box = gpwQ kN lam ∧ ante = hp.val ∧
              grc14DagSize p + grc14DagSize q + 5 ≤ gpwVal kN then
            some ⟨psi, .tail (lam := lam)
              (by rw [← he.1, ← grc14ImpView_inv h1]; exact hp.property)
              (by rw [← he.1, ← grc14ImpView_inv h1, ← he.2.1, ← grc14ImpView_inv h2]
                  exact hq.property) he.2.2⟩
          else none
    | _, _ => none

/-- The public executable answer, discarding only its kernel-checked derivation. -/
def grc14DagInfer (Ax : Tree) (p : grc14Dag) : Option Tree :=
  (grc14DagCheck Ax p).map Subtype.val

theorem grc14DagInfer_sound {Ax s : Tree} {p : grc14Dag}
    (h : grc14DagInfer Ax p = some s) : grc14DagR Ax p s := by
  unfold grc14DagInfer at h
  cases hc : grc14DagCheck Ax p with
  | none => simp [hc] at h
  | some v =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact v.property

/-- Completeness: every derivation is accepted by the finite checker. -/
theorem grc14DagInfer_complete {Ax s : Tree} {p : grc14Dag}
    (h : grc14DagR Ax p s) : grc14DagInfer Ax p = some s := by
  induction h with
  | @old t s c h =>
    have hc := gpwChk_of_R h
    unfold grc14DagInfer
    simp only [grc14DagCheck]
    split
    · rename_i he
      rw [hc] at he
      cases he
    · rename_i s' c' he
      have ee := he.symm.trans hc
      simp only [Option.some.injEq, Prod.mk.injEq] at ee
      have hs : s' = s := ee.1
      subst s'
      rfl
  | @mp p q A B hp hq ihp ihq =>
    unfold grc14DagInfer at ihp ihq ⊢
    cases ep : grc14DagCheck Ax p with
    | none => simp [ep] at ihp
    | some vp =>
      cases eq : grc14DagCheck Ax q with
      | none => simp [eq] at ihq
      | some vq =>
        rcases vp with ⟨sp, hsp⟩
        rcases vq with ⟨sq, hsq⟩
        simp only [ep, Option.map_some, Option.some.injEq] at ihp
        simp only [eq, Option.map_some, Option.some.injEq] at ihq
        subst sp
        subst sq
        simp [grc14DagCheck, ep, eq, grc14ImpView, gpwImp]
  | @nec p kN s hp hk ih =>
    unfold grc14DagInfer at ih ⊢
    cases ep : grc14DagCheck Ax p with
    | none => simp [ep] at ih
    | some vp =>
      rcases vp with ⟨sp, hsp⟩
      simp only [ep, Option.map_some, Option.some.injEq] at ih
      subst sp
      simp [grc14DagCheck, ep, hk]
  | @reuse p q kN lam psi hp hq hk ihp ihq =>
    unfold grc14DagInfer at ihp ihq ⊢
    cases ep : grc14DagCheck Ax p with
    | none => simp [ep] at ihp
    | some vp =>
      cases eq : grc14DagCheck Ax q with
      | none => simp [eq] at ihq
      | some vq =>
        rcases vp with ⟨sp, hsp⟩
        rcases vq with ⟨sq, hsq⟩
        simp only [ep, Option.map_some, Option.some.injEq] at ihp
        simp only [eq, Option.map_some, Option.some.injEq] at ihq
        subst sp
        subst sq
        simp [grc14DagCheck, ep, eq, hk, grc14ImpView, gpwImp]
  | @«seal» q kN lam psi hq ih =>
    unfold grc14DagInfer at ih ⊢
    cases eq : grc14DagCheck Ax q with
    | none => simp [eq] at ih
    | some vq =>
      rcases vq with ⟨sq, hsq⟩
      simp only [eq, Option.map_some, Option.some.injEq] at ih
      subst sq
      simp [grc14DagCheck, eq, grc14ImpView, gpwImp]
  | @tail p q kN lam psi hp hq hk ihp ihq =>
    unfold grc14DagInfer at ihp ihq ⊢
    cases ep : grc14DagCheck Ax p with
    | none => simp [ep] at ihp
    | some vp =>
      cases eq : grc14DagCheck Ax q with
      | none => simp [eq] at ihq
      | some vq =>
        rcases vp with ⟨sp, hsp⟩
        rcases vq with ⟨sq, hsq⟩
        simp only [ep, Option.map_some, Option.some.injEq] at ihp
        simp only [eq, Option.map_some, Option.some.injEq] at ihq
        subst sp
        subst sq
        simp [grc14DagCheck, ep, eq, hk, grc14ImpView, gpwImp]

/-- A structural parser for the actual tree serialization. Old accepted proofs
are forks; all new instructions have a stem at their root. -/
def grc14DagRead : Tree → Option grc14Dag
  | .fork a b => some (.old (.fork a b))
  | .stem (.fork (.stem .leaf) (.fork p q)) =>
      match grc14DagRead p, grc14DagRead q with
      | some p, some q => some (.mp p q)
      | _, _ => none
  | .stem (.fork (.stem (.stem (.stem .leaf))) (.fork kN p)) =>
      (grc14DagRead p).map (.nec kN)
  | .stem (.fork (.stem (.stem .leaf)) (.fork kN (.fork p q))) =>
      match grc14DagRead p, grc14DagRead q with
      | some p, some q => some (.reuse kN p q)
      | _, _ => none
  | .stem (.fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN q)) =>
      (grc14DagRead q).map (.seal kN)
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem .leaf)))))
      (.fork kN (.fork p q))) =>
      match grc14DagRead p, grc14DagRead q with
      | some p, some q => some (.tail kN p q)
      | _, _ => none
  | _ => none

/-- Accepted certificates round-trip through the literal serialized tree. -/
theorem grc14DagRead_code {Ax s : Tree} {p : grc14Dag}
    (h : grc14DagR Ax p s) : grc14DagRead (grc14DagCode p) = some p := by
  induction h with
  | @old t s c ht =>
    have hc := gpwChk_of_R ht
    cases t with
    | leaf => simp [gpwChk] at hc
    | stem t => simp [gpwChk] at hc
    | fork a b => rfl
  | mp hp hq ihp ihq => simp [grc14DagCode, Tree.num, grc14DagRead, ihp, ihq]
  | nec hp hk ih => simp [grc14DagCode, Tree.num, grc14DagRead, ih]
  | reuse hp hq hk ihp ihq => simp [grc14DagCode, Tree.num, grc14DagRead, ihp, ihq]
  | «seal» hq ih => simp [grc14DagCode, Tree.num, grc14DagRead, ih]
  | tail hp hq hk ihp ihq => simp [grc14DagCode, Tree.num, grc14DagRead, ihp, ihq]

/-- A total checker on trees, including a finite re-encoding check. -/
def grc14DagTreeCheck (Ax t : Tree) : Option Tree :=
  match grc14DagRead t with
  | none => none
  | some p => if grc14DagCode p = t then grc14DagInfer Ax p else none

theorem grc14DagTreeCheck_complete {Ax s : Tree} {p : grc14Dag}
    (h : grc14DagR Ax p s) : grc14DagTreeCheck Ax (grc14DagCode p) = some s := by
  simp [grc14DagTreeCheck, grc14DagRead_code h, grc14DagInfer_complete h]

theorem grc14DagTreeCheck_sound {Ax t s : Tree}
    (h : grc14DagTreeCheck Ax t = some s) :
    ∃ p, grc14DagCode p = t ∧ grc14DagR Ax p s := by
  unfold grc14DagTreeCheck at h
  cases hr : grc14DagRead t with
  | none => simp [hr] at h
  | some p =>
    by_cases he : grc14DagCode p = t
    · simp [hr, he] at h
      exact ⟨p, he, grc14DagInfer_sound h⟩
    · simp [hr, he] at h

end Gat
end TreeCalculus

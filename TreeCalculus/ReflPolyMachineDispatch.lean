/-
# Affine finite dispatch for word machines

**`rpc14MachineCase_an`** preserves one selected configuration resource across
a finite safe shape test when the bound fields do not escape into the result.
**`rpc14MachineProject_an`** checks every fixed-depth field projection with
safe coefficient one. These are statements about the existing `rptAn`, rather
than semantic size bounds substituted for syntactic acceptance.

Not proved here. The helpers alone are not a table compiler, polynomial clock,
or machine-completeness result. All calls still require verified earlier
signatures, as required by the original checker.
-/
import TreeCalculus.ReflPolyMachineTransfer

namespace TreeCalculus
namespace Tree

theorem rpc14MachineAdd_nil (cs : List Nat) : rptVAdd cs [] = cs := by
  cases cs <;> rfl

theorem rpc14MachineMax_self (cs : List Nat) : rptVMax cs cs = cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [rptVMax, ih]

theorem rpc14MachineZeroSmulAdd (i j : Nat) (h : j ≤ i) :
    rptVAdd (rptUnit i) (rptVSmul 0 (rptUnit j)) = rptUnit i := by
  induction i generalizing j with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    rfl
  | succ i ih =>
    cases j with
    | zero =>
      change 0 :: rptVAdd (rptUnit i) [] = 0 :: rptUnit i
      rw [rpc14MachineAdd_nil]
    | succ j =>
      change 0 :: rptVAdd (rptUnit i) (rptVSmul 0 (rptUnit j)) = 0 :: rptUnit i
      rw [ih j (by omega)]

theorem rpc14MachineCall_an (sigs : List RptSig) (Γ : List RptK)
    (f i : Nat) (σ : RptSig) (hf : sigs[f]? = some σ) (hc : σ.c = 1)
    (hi : Γ[i]? = some .sf) :
    rpc14MachineAn sigs Γ (.call f (.fork .leaf (.var i))) (rptUnit i) := by
  simp [rpc14MachineAn, rptAn, hf, hc, hi, rptZero, rpc14MachineSmul_one]

/-- The guard's result is inspected locally and discarded. Each alternative
retains the same old configuration variable once, after its binder shift. -/
theorem rpc14MachineCase_an (sigs : List RptSig) (Γ : List RptK)
    (e z s f : FO) (i j : Nat) (hji : j ≤ i)
    (he : rpc14MachineAn sigs Γ e (rptUnit j))
    (hz : rpc14MachineAn sigs Γ z (rptUnit i))
    (hs : rpc14MachineAn sigs (.sf :: Γ) s (rptUnit (i+1)))
    (hf : rpc14MachineAn sigs (.sf :: .sf :: Γ) f (rptUnit (i+2))) :
    rpc14MachineAn sigs Γ (.case e z s f) (rptUnit i) := by
  obtain ⟨se, ze, he⟩ := he
  obtain ⟨sz, zz, hz⟩ := hz
  obtain ⟨ss, zs, hs⟩ := hs
  obtain ⟨sf, zf, hf⟩ := hf
  simp [rpc14MachineAn, rptAn, he, hz, hs, hf, rpc14MachineUnit_nonzero,
    rptUnit, rptM, rptSplit, rpc14MachineMax_self, rpc14MachineZeroSmulAdd i j hji]

/-- `true` selects a fork's first child, `false` its second. Both select a
stem's child. Fixed-depth projection never recurses on a safe value. -/
def rpc14MachineProjectFO : List Bool → Nat → FO
  | [], i => .var i
  | b :: path, i =>
    .case (.var i) .leaf (rpc14MachineProjectFO path 0)
      (rpc14MachineProjectFO path (if b then 1 else 0))

theorem rpc14MachineProject_an (sigs : List RptSig) (path : List Bool) :
    ∀ Γ i, Γ[i]? = some .sf →
      rpc14MachineAn sigs Γ (rpc14MachineProjectFO path i) (rptUnit i) := by
  induction path with
  | nil =>
    intro Γ i hi
    simp [rpc14MachineAn, rpc14MachineProjectFO, rptAn, hi]
  | cons b path ih =>
    intro Γ i hi
    obtain ⟨s1, z1, h1⟩ := ih (.sf :: Γ) 0 rfl
    cases b with
    | false =>
      obtain ⟨s2, z2, h2⟩ := ih (.sf :: .sf :: Γ) 0 rfl
      simp [rpc14MachineAn, rpc14MachineProjectFO, rptAn, hi,
        rpc14MachineUnit_nonzero, h1, h2, rptUnit, rptM, rptSplit,
        rptVMax, rptVAdd, rpc14MachineSmul_one]

    | true =>
      obtain ⟨s2, z2, h2⟩ := ih (.sf :: .sf :: Γ) 1 rfl
      simp [rpc14MachineAn, rpc14MachineProjectFO, rptAn, hi,
        rpc14MachineUnit_nonzero, h1, h2, rptUnit, rptM, rptSplit,
        rptVMax, rptVAdd, rpc14MachineSmul_one]

def rpc14MachineKnown (sigs : List RptSig) (f : Nat) : Prop :=
  ∃ σ, sigs[f]? = some σ ∧ σ.c = 1

def rpc14MachineCallFO (f i : Nat) : FO := .call f (.fork .leaf (.var i))

theorem rpc14MachineKnown_an (sigs : List RptSig) (Γ : List RptK) (f i : Nat)
    (hf : rpc14MachineKnown sigs f) (hi : Γ[i]? = some .sf) :
    rpc14MachineAn sigs Γ (rpc14MachineCallFO f i) (rptUnit i) := by
  obtain ⟨σ, hf, hc⟩ := hf
  exact rpc14MachineCall_an sigs Γ f i σ hf hc hi

def rpc14MachineTopFO (path : List Bool) (f0 f1 f2 i : Nat) : FO :=
  .case (rpc14MachineProjectFO path i) (rpc14MachineCallFO f0 i)
    (rpc14MachineCallFO f1 (i+1)) (rpc14MachineCallFO f2 (i+2))

theorem rpc14MachineTop_an (sigs : List RptSig) (Γ : List RptK)
    (path : List Bool) (f0 f1 f2 i : Nat)
    (h0 : rpc14MachineKnown sigs f0) (h1 : rpc14MachineKnown sigs f1)
    (h2 : rpc14MachineKnown sigs f2) (hi : Γ[i]? = some .sf) :
    rpc14MachineAn sigs Γ (rpc14MachineTopFO path f0 f1 f2 i) (rptUnit i) := by
  apply rpc14MachineCase_an sigs Γ _ _ _ _ i i (Nat.le_refl _)
  · exact rpc14MachineProject_an sigs path Γ i hi
  · exact rpc14MachineKnown_an sigs Γ f0 i h0 hi
  · exact rpc14MachineKnown_an sigs (.sf :: Γ) f1 (i+1) h1 (by simpa using hi)
  · exact rpc14MachineKnown_an sigs (.sf :: .sf :: Γ) f2 (i+2) h2 (by simpa using hi)

def rpc14MachineRowFO (row : List Nat) (i : Nat) : FO :=
  .case (rpc14MachineProjectFO [false, true] i)
    (rpc14MachineTopFO [false, false]
      (row[0]?.getD 0) (row[1]?.getD 0) (row[2]?.getD 0) i)
    (rpc14MachineTopFO [false, false]
      (row[3]?.getD 0) (row[4]?.getD 0) (row[5]?.getD 0) (i+1))
    (rpc14MachineTopFO [false, false]
      (row[6]?.getD 0) (row[7]?.getD 0) (row[8]?.getD 0) (i+2))

theorem rpc14MachineRow_an (sigs : List RptSig) (Γ : List RptK)
    (row : List Nat) (i : Nat)
    (hr : ∀ k : Nat, rpc14MachineKnown sigs (row[k]?.getD 0)) (hi : Γ[i]? = some .sf) :
    rpc14MachineAn sigs Γ (rpc14MachineRowFO row i) (rptUnit i) := by
  apply rpc14MachineCase_an sigs Γ _ _ _ _ i i (Nat.le_refl _)
  · exact rpc14MachineProject_an sigs [false, true] Γ i hi
  · exact rpc14MachineTop_an sigs Γ _ _ _ _ i (hr 0) (hr 1) (hr 2) hi
  · exact rpc14MachineTop_an sigs (.sf :: Γ) _ _ _ _ (i+1)
      (hr 3) (hr 4) (hr 5) (by simpa using hi)
  · exact rpc14MachineTop_an sigs (.sf :: .sf :: Γ) _ _ _ _ (i+2)
      (hr 6) (hr 7) (hr 8) (by simpa using hi)

/-- The current unary state suffix is in variable zero. Only the original
configuration is passed to a selected transfer. Missing states halt. -/
def rpc14MachineSelectFO : List (List Nat) → Nat → FO
  | [], i => rpc14MachineCallFO 0 i
  | row :: rows, i =>
    .case (.var 0) (rpc14MachineRowFO row i)
      (rpc14MachineSelectFO rows (i+1)) (rpc14MachineCallFO 0 (i+2))

theorem rpc14MachineSelect_an (sigs : List RptSig) (rows : List (List Nat))
    (h0 : rpc14MachineKnown sigs 0)
    (hr : ∀ row ∈ rows, ∀ k : Nat, rpc14MachineKnown sigs (row[k]?.getD 0)) :
    ∀ Γ i, 0 < i → Γ[0]? = some .sf → Γ[i]? = some .sf →
      rpc14MachineAn sigs Γ (rpc14MachineSelectFO rows i) (rptUnit i) := by
  induction rows with
  | nil =>
    intro Γ i _ _ hi
    exact rpc14MachineKnown_an sigs Γ 0 i h0 hi
  | cons row rows ih =>
    intro Γ i hpos hg hi
    apply rpc14MachineCase_an sigs Γ _ _ _ _ i 0 (Nat.zero_le _)
    · exact ⟨.c 1, .c 0, by simp [rptAn, hg]⟩
    · exact rpc14MachineRow_an sigs Γ row i (hr row (by simp)) hi
    · exact ih (fun row hrow => hr row (by simp [hrow])) (.sf :: Γ) (i+1)
        (by omega) rfl (by simpa using hi)
    · exact rpc14MachineKnown_an sigs (.sf :: .sf :: Γ) 0 (i+2) h0 (by simpa using hi)

def rpc14MachineStepFO (rows : List (List Nat)) : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.var 2) (rpc14MachineSelectFO rows 3) (rpc14MachineCallFO 0 4))

theorem rpc14MachineOuter_an (sigs : List RptSig) (B : FO)
    (hB : rpc14MachineAn sigs [.sf, .sf, .sf, .nrm, .no] B (rptUnit 2)) :
    rpc14MachineAn sigs [.sf, .nrm, .no] (.case (.var 0) .leaf .leaf B) [1] := by
  obtain ⟨st, sz, hB⟩ := hB
  simp [rpc14MachineAn, rptAn, hB, rptUnit, rptZero,
    rptM, rptSplit, rptVAdd, rptVMax, rptVSmul, rptMulC]

theorem rpc14MachineStep_an (sigs : List RptSig) (rows : List (List Nat))
    (h0 : rpc14MachineKnown sigs 0)
    (hr : ∀ row ∈ rows, ∀ k : Nat, rpc14MachineKnown sigs (row[k]?.getD 0)) :
    rpc14MachineAn sigs [.sf, .nrm, .no] (rpc14MachineStepFO rows) [1] := by
  have hb : rpc14MachineAn sigs [.sf, .sf, .sf, .nrm, .no]
      (.case (.var 1) (.var 2) (rpc14MachineSelectFO rows 3) (rpc14MachineCallFO 0 4))
      (rptUnit 2) := by
    apply rpc14MachineCase_an sigs _ _ _ _ _ 2 1 (by omega)
    · exact ⟨.c 1, .c 0, rfl⟩
    · exact ⟨.c 1, .c 0, rfl⟩
    · exact rpc14MachineSelect_an sigs rows h0 hr _ 3 (by omega) rfl rfl
    · exact rpc14MachineKnown_an sigs _ 0 4 h0 rfl
  exact rpc14MachineOuter_an sigs _ hb

end Tree
end TreeCalculus

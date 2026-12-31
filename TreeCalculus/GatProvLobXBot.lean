/-
# Robust cooperation: FairBots with different budgets cooperate, by bounded Löb for provability

Critch's robust cooperation criterion (J. Symbolic Logic 2019, the
application of his bounded Löb theorem; also Barasz et al., arXiv:1401.5577),
as a theorem about any sized graded provability system `GpwSys`
(`GatProvLobX`), then instantiated to the FairBots of `GatProvLobBot`. It is
Löb's theorem for provability, not the guarded or graded Löb rules.

**The abstract theorem** (`gpwRobust`). Let `A`, `B` be sentences ("bot 1
cooperates with bot 2", "bot 2 cooperates with bot 1") with

  `⊢_{mA} □ₖ B ⇒ A`   and   `⊢_{mB} □ₗ A ⇒ B`

(each FairBot cooperates when it finds, within its budget, a proof that the
other cooperates). If, with `s = sz A + sz B`, `b = B k + B l`, `K = gpwK S`,

  `2mA + 2mB + 1760 s + 1880 b + 620 K ≤ l`  and  `2mA + 3mB + 1770 s + 1890 b + 640 K ≤ k`,

then `⊢ A`, at cost `2mA + 2mB + 1200 s + 1300 b + 420 K`. No conjunction is
needed: at the grade `n = 2mA + 2mB + 1760 s + 1880 b + 620 K ≤ l` the system
proves `□ₙ A ⇒ A`, by provability of provability (`□ₙ A ⇒ □□ₙ A`),
monotonicity (`□ₙ A ⇒ □ₗ A`, so `□ₙ A ⇒ B` and, under the box, `□□ₙ A ⇒ □B`),
monotonicity again (`□ B ⇒ □ₖ B`) and the first hypothesis, and then bounded
Löb (`gpwLob`) at grade `n` gives `A`. By symmetry (`gpwRobust_both`) both
sentences are provable when both budgets pass both thresholds. Every
derivability condition used is a field of `GpwSys`; in the system over trees
`GatProvLobXSys` they are instances of its one generic rule.

**Round 9's system is a sized system** (`gpwOfGpv`): a `GpvSys`, whose costs
are constants, is a `GpwSys` with sizes and numeral sizes all `0` and constants
`κ` its own costs; for `GatProvLobTree.gpvTreeSys`, `gpwK = 52`
(`gpwOfGpv_tree_K`).

**FairBots with different budgets cooperate** (`gpwFair_robust`): in the
system of `GatProvLobTree`, where FairBot's definition is the axiom
`□ₖ (play Y (fair k)) ⇒ play (fair k) Y` of cost 1, for all budgets
`k, l ≥ 33290`,

  `gpvPlays (fair k) (fair l) ∧ gpvPlays (fair l) (fair k)`,

so FairBot with budget `k` and FairBot with budget `l` cooperate with each
other, whether or not `k = l`.

* **`gpwRobust`**, `gpwRobust_both`   **robust cooperation in any `GpwSys`**, with explicit
                                   thresholds
* `gpwOfGpv`, `gpwOfGpv_tree_K`    a `GpvSys` as a `GpwSys` (sizes 0)
* **`gpwFair_robust`**             **`33290 ≤ k → 33290 ≤ l → gpvPlays (fair k) (fair l) ∧
                                   gpvPlays (fair l) (fair k)`**
* `gpwFair_robust_prv`             the proofs found, and their cost

Not proved here. The FairBots of the instance are round 9's symbolic bots:
FairBot is not a tree here (`GatFairBot` builds one, and `GatFairBotGames`
proves robust cooperation for it), its move is defined by the system's bounded
provability, and the system knows its definition through an axiom scheme;
that system's costs count inferences and evaluation fuel, not sizes (the
sized system `GatProvLobXSys` has no FairBot). Its checker and bounded proof
search are trees (`GatProvLobXProg`: `gpwCT`, `gpwSearchT`), but no FairBot tree
is built from them: that needs a fixed point through which the bot names its
own code, and an axiom scheme `Ax` (a tree, itself defined by a fixed point,
since its outputs mention the bots that search with it) whose instances tell
the system FairBot's definition, with the fuel of those instances bounded so
that the hypothesis of Löb is cheap. The thresholds are what the proof gives;
nothing is said about smaller budgets.
-/
import TreeCalculus.GatProvLobX
import TreeCalculus.GatProvLobBot

namespace TreeCalculus
namespace Gat

/-- **Robust cooperation in a sized provability system (Critch).** From
`⊢_{mA} □ₖ B ⇒ A` and `⊢_{mB} □ₗ A ⇒ B`, for `k`, `l` above the thresholds,
`⊢ A`. -/
theorem gpwRobust (S : GpwSys) {A Bs : S.Sen} {k l mA mB : Nat}
    (hA : S.Pf mA (S.imp (S.box k Bs) A)) (hB : S.Pf mB (S.imp (S.box l A) Bs))
    (hl : 2 * mA + 2 * mB + 1760 * (S.sz A + S.sz Bs) + 1880 * (S.B k + S.B l) + 620 * gpwK S ≤ l)
    (hk : 2 * mA + 3 * mB + 1770 * (S.sz A + S.sz Bs) + 1890 * (S.B k + S.B l) + 640 * gpwK S ≤ k) :
    S.Pf (2 * mA + 2 * mB + 1200 * (S.sz A + S.sz Bs) + 1300 * (S.B k + S.B l) + 420 * gpwK S) A := by
  obtain ⟨s, hs⟩ : ∃ s, s = S.sz A + S.sz Bs := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S.B k + S.B l := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = gpwK S := ⟨_, rfl⟩
  have hK' : K = S.κI + S.κB + S.κL + S.κK + S.κS + S.κN + S.κM + S.κDi + S.κIn + S.κE
      + S.κDg + S.cMP + S.gD := hK
  rw [← hs, ← hb, ← hK] at hl hk ⊢
  have cI : S.κI ≤ K := by omega
  have cB : S.κB ≤ K := by omega
  have cK : S.κK ≤ K := by omega
  have cS : S.κS ≤ K := by omega
  have cN : S.κN ≤ K := by omega
  have cM : S.κM ≤ K := by omega
  have cDi : S.κDi ≤ K := by omega
  have cIn : S.κIn ≤ K := by omega
  have cE : S.κE ≤ K := by omega
  have cMP : S.cMP ≤ K := by omega
  have cgD : S.gD ≤ K := by omega
  clear hK'
  -- the Löb grade
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * mA + 2 * mB + 1760 * s + 1880 * b + 620 * K := ⟨_, rfl⟩
  have hnl : n ≤ l := by omega
  have hBn : S.B n ≤ b := by have := S.B_mono hnl; omega
  have hgE := S.gE_le n
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = mB + 7 * s + 6 * b + 11 * K := ⟨_, rfl⟩
  have hgk : m3 + (n + S.gE n) + S.gD ≤ k := by omega
  have hBg : S.B (m3 + (n + S.gE n) + S.gD) ≤ b := by have := S.B_mono hgk; omega
  have hBe : S.B (n + S.gE n) ≤ b := by have := S.B_mono (show n + S.gE n ≤ k by omega); omega
  have hBm : S.B m3 ≤ b := by have := S.B_mono (show m3 ≤ k by omega); omega
  have hBk : S.B k ≤ b := by omega
  have hBl : S.B l ≤ b := by omega
  -- sizes
  have sA : S.sz A ≤ s := by omega
  have sB : S.sz Bs ≤ s := by omega
  have xn : S.sz (S.box n A) ≤ s + b + K := by have := S.szBox n A; omega
  have xl : S.sz (S.box l A) ≤ s + b + K := by have := S.szBox l A; omega
  have yy : S.sz (S.box (n + S.gE n) (S.box n A)) ≤ s + 2 * b + 2 * K := by
    have := S.szBox (n + S.gE n) (S.box n A); omega
  have zg : S.sz (S.box (m3 + (n + S.gE n) + S.gD) Bs) ≤ s + b + K := by
    have := S.szBox (m3 + (n + S.gE n) + S.gD) Bs; omega
  have zk : S.sz (S.box k Bs) ≤ s + b + K := by have := S.szBox k Bs; omega
  -- □ₙ A ⇒ □_{e} □ₙ A
  have p1 := S.mono (m := s + 3 * b + K) (by omega) (S.intNec n A)
  -- □ₙ A ⇒ □ₗ A, so □ₙ A ⇒ B
  have p2 := S.mono (m := s + 2 * b + K) (by omega) (S.boxMono A hnl)
  have p3 := S.mono (m := m3) (by omega) (gpwSyl S.toGpwProp p2 hB)
  -- under the box: □_e □ₙ A ⇒ □_g B
  have p4 := S.nec p3 (Nat.le_refl m3)
  have p5 := S.dist m3 (n + S.gE n) (S.box n A) Bs
  have p6 := S.mono (m := m3 + 3 * s + 6 * b + 5 * K) (by omega) (S.mp p5 p4)
  have p7 := S.mono (m := m3 + 10 * s + 17 * b + 20 * K) (by omega) (gpwSyl S.toGpwProp p1 p6)
  -- □_g B ⇒ □ₖ B, and the first hypothesis
  have p8 := S.mono (m := s + 2 * b + K) (by omega) (S.boxMono (b := k) Bs hgk)
  have p9 := S.mono (m := m3 + 17 * s + 25 * b + 33 * K) (by omega) (gpwSyl S.toGpwProp p7 p8)
  have p10 := S.mono (m := mA + mB + 30 * s + 40 * b + 60 * K) (by omega)
    (gpwSyl S.toGpwProp p9 hA)
  -- bounded Löb at grade n
  have hL := gpwLob S (ψ := A) (k := n) (m := mA + mB + 30 * s + 40 * b + 60 * K) p10
    (by rw [← hK]; omega)
  rw [← hK] at hL
  exact S.mono (by omega) hL

/-- **Both bots cooperate**, when both budgets pass both thresholds. -/
theorem gpwRobust_both (S : GpwSys) {A Bs : S.Sen} {k l mA mB : Nat}
    (hA : S.Pf mA (S.imp (S.box k Bs) A)) (hB : S.Pf mB (S.imp (S.box l A) Bs))
    (hk : 3 * mA + 3 * mB + 1770 * (S.sz A + S.sz Bs) + 1890 * (S.B k + S.B l) + 640 * gpwK S ≤ k)
    (hl : 3 * mA + 3 * mB + 1770 * (S.sz A + S.sz Bs) + 1890 * (S.B k + S.B l) + 640 * gpwK S ≤ l) :
    (∃ n, S.Pf n A) ∧ ∃ n, S.Pf n Bs := by
  exact ⟨⟨_, gpwRobust S hA hB (by omega) (by omega)⟩, ⟨_, gpwRobust S hB hA (by omega) (by omega)⟩⟩

/-- **A `GpvSys` (constant costs) as a sized system**, with all sizes `0`. -/
def gpwOfGpv (S : GpvSys) : GpwSys where
  Sen := S.Sen
  imp := S.imp
  Pf := S.Pf
  mono := S.mono
  sz := fun _ => 0
  κI := 0
  szImp := fun _ _ => Nat.zero_le _
  cMP := S.cMP
  mp := S.mp
  κK := S.cK
  axK := fun φ ψ => S.mono (by simp) (S.axK φ ψ)
  κS := S.cS
  axS := fun φ ψ χ => S.mono (by simp) (S.axS φ ψ χ)
  box := S.box
  B := fun _ => 0
  B_mono := fun _ => Nat.le_refl _
  κB := 0
  szBox := fun _ _ => Nat.zero_le _
  κN := S.cNec
  nec := fun h hk => S.mono (by simp) (S.nec h hk)
  κM := S.cMono
  boxMono := fun φ h => S.mono (by simp) (S.boxMono φ h)
  gD := S.gD
  κDi := S.cDist
  dist := fun a b φ ψ => S.mono (by simp) (S.dist a b φ ψ)
  gE := fun _ => S.gE
  κE := S.gE
  gE_le := fun _ => by simp
  κIn := S.cInt
  intNec := fun k φ => S.mono (by simp) (S.intNec k φ)
  diag := S.diag
  κL := 0
  szDiag := fun _ _ => Nat.zero_le _
  κDg := S.cDiag
  diagFwd := fun a ψ => S.mono (by simp) (S.diagFwd a ψ)
  diagBwd := fun a ψ => S.mono (by simp) (S.diagBwd a ψ)

theorem gpwOfGpv_tree_K : gpwK (gpwOfGpv gpvTreeSys) = 52 := by
  simp [gpwK, gpwOfGpv, gpvTreeSys]

theorem gpwOfGpv_sz (S : GpvSys) (φ : S.Sen) : (gpwOfGpv S).sz φ = 0 := rfl

theorem gpwOfGpv_B (S : GpvSys) (k : Nat) : (gpwOfGpv S).B k = 0 := rfl

/-- The proofs behind robust cooperation, in round 9's system: for
`k, l ≥ 33290`, the system proves at cost at most `21844` that FairBot with
budget `k` cooperates with FairBot with budget `l`. -/
theorem gpwFair_robust_prv {k l : Nat} (hk : 33290 ≤ k) (hl : 33290 ≤ l) :
    gpvPrv 21844 (.play (.fair k) (.fair l)) := by
  have hA : gpvPrv 1 (.imp (gpvBx k (.play (.fair l) (.fair k))) (.play (.fair k) (.fair l))) :=
    ⟨.fair k (.fair l), rfl, Nat.le_refl _⟩
  have hB : gpvPrv 1 (.imp (gpvBx l (.play (.fair k) (.fair l))) (.play (.fair l) (.fair k))) :=
    ⟨.fair l (.fair k), rfl, Nat.le_refl _⟩
  have e1 : (gpwOfGpv gpvTreeSys).sz (.play (.fair k) (.fair l)) = 0 := rfl
  have e2 : (gpwOfGpv gpvTreeSys).sz (.play (.fair l) (.fair k)) = 0 := rfl
  have h := gpwRobust (gpwOfGpv gpvTreeSys) (A := .play (.fair k) (.fair l))
    (Bs := .play (.fair l) (.fair k)) (k := k) (l := l) (mA := 1) (mB := 1) hA hB
    (by simp only [gpwOfGpv_B, gpwOfGpv_tree_K]; rw [e1, e2]; omega)
    (by simp only [gpwOfGpv_B, gpwOfGpv_tree_K]; rw [e1, e2]; omega)
  simp only [gpwOfGpv_B, gpwOfGpv_tree_K] at h
  have h' : gpvPrv (2 * 1 + 2 * 1 + 1200 * (0 + 0) + 1300 * (0 + 0) + 420 * 52)
      (.play (.fair k) (.fair l)) := h
  exact gpvPrv_mono (by omega) h'

/-- **Robust cooperation (Critch): FairBots with budgets `k, l ≥ 33290`
cooperate with each other**, by bounded Löb for provability. -/
theorem gpwFair_robust {k l : Nat} (hk : 33290 ≤ k) (hl : 33290 ≤ l) :
    gpvPlays (.fair k) (.fair l) ∧ gpvPlays (.fair l) (.fair k) :=
  ⟨gpvSound_prv (gpwFair_robust_prv hk hl), gpvSound_prv (gpwFair_robust_prv hl hk)⟩

end Gat
end TreeCalculus

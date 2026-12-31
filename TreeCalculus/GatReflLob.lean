/-
# A checker that trusts itself: graded Löb for GAT certificates

`GradedLob` proves Löb's rule for the partial-correctness box `GBox` ("every
run that finishes within `(n, k)` is right") with a one-unfolding shift
(`glob`), and refutes it for the total box `TBox` ("every run finishes within
`(n, k)` and is right") at every grade (`tbox_lob_fails`). This module builds
a GAT checker that trusts *itself* and reads those two results off it.

**The reflective checker.** Certificates are codes `gtEnc P J d` of checker
inputs under any number of *reflection marks* `△ ·` (`glMark m`). A mark says
"the certificate inside is accepted by this checker". The checker
`glR = fixD glStep` is a fixed point: on a mark it consults itself on the
inside, on a plain code it runs the runnable checker `gxCheckT` of `GatRun`,
on a leaf it answers `ff`. Its step `glStep` is a closed tree, and `glR` is
an ordinary tree run on disp's evaluator.

**Self-trust is sound one grade down.** The step preserves the box
`GBox glCert glVerdict` (every acceptance of a certificate within the grade
is right) at every grade, so by `glob_all` the fixed point is sound at every
grade (`glR_sound`): a certificate accepted within any budget has a derivable
judgement inside, whatever the number of marks. The consultation of itself is
exactly one grade down: a mark costs exactly 22 of disp's steps and 21
copies (`glR_stem_within`), so a certificate with `m` marks is accepted within
`(N, K)` iff its code is accepted within `(N - 22m, K - 21m)` (`glR_tower`).
`glR` accepts exactly the certificates of accepted derivations, each at some
budget (`glR_accepts_iff`).

**Total self-trust fails at every grade.** For the total box (every *valid*
certificate is accepted within `(N, K)`):
* the reflective checker is total at no grade (`glR_total_fails`), since a
  certificate with `N + 1` marks needs more than `N` steps: the claim "this
  will be accepted within budget" is false of it at every budget, although
  every valid certificate is accepted at some budget;
* the Löb rule fails at every grade (`gl_selfTrust`, the instance of
  `tbox_lob_fails`): the identity preserves the total box, and its fixed
  point, the checker that accepts a certificate when it accepts it, accepts
  nothing, while it is partially sound at every grade (vacuously).

**What the analogy is.** `GBox A B n k f` becomes "acceptances by `f` within
`(n, k)` are right" with `A = glCert`, `B = glVerdict`; `glob` becomes
`glR_sound`, the shift `(17, 18)` of an unfolding becomes the exact price
`(22, 21)` of a mark; `tbox_lob_fails` becomes `gl_selfTrust` with `A` the
valid certificates and `B` acceptance. **What it is not.** The costs are disp's
(`EvalDisp`, `EvalDS`), not the `EvalC` steps of `GatRefl`'s budgeted
provability: on a code, `gxCheckT` gives the same verdict on both evaluators
(`Eval → EvalD`, and `EvalD` is deterministic), but its disp cost is not
computed here, only the cost of the marks. The self-trust is a checker
consulting itself on a certificate format, not a theory proving statements
about its own provability: a GAT has no implication, so Löb's theorem
`□(□φ → φ) → □φ` is not stated inside any theory (`GatReflCode` states the
reflection rule inside a GAT with dependent sorts).

* `glCodeArm`, `glArmAt`, `glBody`, `glStep`, **`glR`**   the reflective checker, as trees
* `glStep_eval`, `glStep_disp`, `glStep_ds`, `glBody_code_eval`   its runs
* `glIsCode`, `glCert`, `glClaim`, `glValid`, `glVerdict`, `glMark`   certificates and their meaning
* `glBody_box`, **`glR_sound`**   **`GBox glCert glVerdict N K glR` for all `N K`**: self-trust,
                                  one grade down, is sound at every grade (`glob_all`)
* `glR_unfold_disp`, `glR_unfold_ds`, **`glR_stem_within`**, **`glR_tower`**
                                  **a mark costs exactly 22 steps and 21 copies**
* `glR_code`, `glR_complete`, **`glR_accepts_iff`**, `glR_accepts`
                                  `glR` accepts a certificate (at some budget) iff its code's
                                  derivation is accepted
* **`glR_total_fails`**           the total box fails for `glR` at every grade
* **`gl_selfTrust`**              `tbox_lob_fails` for certificates: pure self-trust preserves the
                                  total box, its fixed point is total at no grade and partially
                                  sound at every grade

Not proved here. The disp cost of `gxCheckT` on a code (only that it
finishes), so the budgets here and those of `GatRefl` are not compared. A
Critch-style bounded Löb theorem for a proof system whose derivability
conditions have counted costs: the certificates here are a format the checker
reads, not derivations in a theory about the checker. (The ninth GAT round proves
one for proof systems over trees: `GatProvLob*`, `GatProvLobX*`.) Whether a checker could
trust itself more cheaply than one unfolding per mark (`FixpointCopy` shows
that copies per unfolding can be lowered for other fixed points; the price
here is that of `fixD`).
-/
import TreeCalculus.GatRefl
import TreeCalculus.GradedLob

namespace TreeCalculus
namespace Gat
open Examples
open Tree.GradedLob (GBox TBox Within glob_all fixD_disp_iff fixD_ds_iff dStep dCopy
  fixD_idL_diverges)
open Tree.SymM (fixD idL idL_eval)

/-! ## The reflective checker as trees -/

/-- The arm for a plain code `△ p q`: `S (K (△ (△ (K gxCheckT)))) △`. On `p`
it gives `S (K gxCheckT) (△ p)`, which on `q` runs `gxCheckT (△ p q)`. -/
def glCodeArm : Tree :=
  .fork (.stem (.fork .leaf (.stem (.stem (.fork .leaf gxCheckT))))) .leaf

/-- What the arm gives on `p`: `S (K gxCheckT) (△ p)`. -/
def glArmAt (p : Tree) : Tree := .fork (.stem (.fork .leaf gxCheckT)) (.stem p)

theorem glCodeArm_eval (p : Tree) : Tree.Eval glCodeArm p (glArmAt p) :=
  .s (.k _ p) (.leaf p) (.stem _ _)

theorem glArmAt_eval {p q r : Tree} (h : Tree.Eval gxCheckT (.fork p q) r) :
    Tree.Eval (glArmAt p) q r :=
  .s (.k _ q) (.stem p q) h

/-- **The body of the reflective checker over `X`**, a triage: on a leaf it
answers `ff`, on a mark `△ u` it asks `X` about `u`, on a plain code `△ p q`
it runs `gxCheckT`. -/
def glBody (X : Tree) : Tree := .fork (.fork .leaf X) glCodeArm

/-- The step `X ↦ glBody X`, as the tree `S (S (K △) (△ △)) (K glCodeArm)`. -/
def glStep : Tree :=
  .fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.stem .leaf))) (.fork .leaf glCodeArm)

/-- **The reflective checker**: the fixed point of `glStep`. On a mark it
consults itself. -/
def glR : Tree := fixD glStep

theorem glStep_notK : Tree.isKLit glStep = false := rfl

theorem glBody_notK (X : Tree) : Tree.isKLit (glBody X) = false := rfl

theorem glBody_dStep (X : Tree) : dStep (glBody X) = 19 := by simp [dStep, glBody_notK]

theorem glBody_dCopy (X : Tree) : dCopy (glBody X) = 19 := by simp [dCopy, glBody_notK]

theorem glStep_eval (X : Tree) : Tree.Eval glStep X (glBody X) :=
  .s (.s (.k _ X) (.stem _ X) (.leaf _)) (.k _ X) (.stem _ _)

theorem glDisp_cast {a b r : Tree} {n m : Nat} (h : Tree.EvalDisp a b r n) (e : n = m) :
    Tree.EvalDisp a b r m := e ▸ h

theorem glDS_cast {a b r : Tree} {n m : Nat} (h : Tree.EvalDS a b r n) (e : n = m) :
    Tree.EvalDS a b r m := e ▸ h

/-- The step costs disp exactly 2 steps. -/
theorem glStep_disp (X : Tree) : Tree.EvalDisp glStep X (glBody X) 2 := by
  have h1 : Tree.EvalDisp (.fork (.stem (.fork .leaf .leaf)) (.stem .leaf)) X
      (.stem (.fork .leaf X)) 1 :=
    glDisp_cast (Tree.EvalDisp.s (Tree.EvalDisp.k .leaf X) (fun _ h => by cases h)
      (Tree.EvalDisp.stem .leaf X) (Tree.EvalDisp.leaf _)) (by simp [Tree.kc, Tree.isKLit])
  exact glDisp_cast (Tree.EvalDisp.s h1 (fun _ h => by cases h) (Tree.EvalDisp.k glCodeArm X)
    (Tree.EvalDisp.stem _ glCodeArm)) (by simp [Tree.kc, Tree.isKLit])

/-- The step makes exactly 2 copies. -/
theorem glStep_ds (X : Tree) : Tree.EvalDS glStep X (glBody X) 2 := by
  have h1 : Tree.EvalDS (.fork (.stem (.fork .leaf .leaf)) (.stem .leaf)) X
      (.stem (.fork .leaf X)) 1 :=
    glDS_cast (Tree.EvalDS.s (Tree.EvalDS.k .leaf X) (fun _ h => by cases h)
      (Tree.EvalDS.stem .leaf X) (Tree.EvalDS.leaf _)) rfl
  exact glDS_cast (Tree.EvalDS.s h1 (fun _ h => by cases h) (Tree.EvalDS.k glCodeArm X)
    (Tree.EvalDS.stem _ glCodeArm)) rfl

/-- On a code the body runs the runnable checker. -/
theorem glBody_code_eval (X : Tree) (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.Eval (glBody X) (gtEnc P J d) (gtBool (check P J d)) :=
  .tfork (glCodeArm_eval _) (glArmAt_eval (gxCheckT_total P J d))

theorem glBody_stem_disp {X u r : Tree} {n : Nat} :
    Tree.EvalDisp (glBody X) (.stem u) r n ↔ ∃ n', Tree.EvalDisp X u r n' ∧ n = n' + 1 := by
  constructor
  · intro h
    unfold glBody at h
    cases h with
    | tstem h => exact ⟨_, h, rfl⟩
  · rintro ⟨n', h, rfl⟩
    exact .tstem h

theorem glBody_stem_ds {X u r : Tree} {k : Nat} :
    Tree.EvalDS (glBody X) (.stem u) r k ↔ Tree.EvalDS X u r k := by
  constructor
  · intro h
    unfold glBody at h
    cases h with
    | tstem h => exact h
  · intro h
    exact .tstem h

/-! ## Certificates and what they claim -/

/-- `a` is the code of a checker input. -/
def glIsCode (a : Tree) : Prop := ∃ P J d, a = gtEnc P J d

/-- **Certificates**: a code under reflection marks, or a leaf. -/
def glCert : Tree → Prop
  | .leaf => True
  | .stem u => glCert u
  | .fork p q => glIsCode (.fork p q)

/-- **What a certificate claims**: the judgement of its code is derivable. -/
def glClaim : Tree → Prop
  | .leaf => False
  | .stem u => glClaim u
  | .fork p q => ∃ P J d, Tree.fork p q = gtEnc P J d ∧ Derivable P J

/-- **A valid certificate**: the derivation of its code is accepted by `check`. -/
def glValid : Tree → Prop
  | .leaf => False
  | .stem u => glValid u
  | .fork p q => ∃ P J d, Tree.fork p q = gtEnc P J d ∧ check P J d = true

/-- **A right verdict**: if it is `tt`, the claim holds. -/
def glVerdict (a r : Tree) : Prop := r = Tree.tt → glClaim a

/-- `m` reflection marks. -/
def glMark : Nat → Tree → Tree
  | 0, a => a
  | m + 1, a => .stem (glMark m a)

theorem glCert_mark (a : Tree) : ∀ m, glCert (glMark m a) = glCert a
  | 0 => rfl
  | m + 1 => glCert_mark a m

theorem glClaim_mark (a : Tree) : ∀ m, glClaim (glMark m a) = glClaim a
  | 0 => rfl
  | m + 1 => glClaim_mark a m

theorem glValid_mark (a : Tree) : ∀ m, glValid (glMark m a) = glValid a
  | 0 => rfl
  | m + 1 => glValid_mark a m

theorem glCert_code (P : Pres) (J : Judgement) (d : Deriv) : glCert (gtEnc P J d) :=
  ⟨P, J, d, rfl⟩

theorem glClaim_code {P : Pres} {J : Judgement} {d : Deriv} (h : glClaim (gtEnc P J d)) :
    Derivable P J := by
  obtain ⟨P', J', d', e, hd⟩ := h
  obtain ⟨rfl, rfl, -⟩ := gtEnc_injective e
  exact hd

theorem gtBool_eq_tt {b : Bool} (h : gtBool b = Tree.tt) : b = true := by
  cases b
  · simp [gtBool, Tree.tt] at h
  · rfl

/-! ## Self-trust is sound one grade down -/

/-- **The step preserves soundness at every grade**: if `X`'s acceptances
within `(n, k)` are right, so are those of the body over `X`. A mark is
answered by a run of `X` inside the same run, so within the same budget. -/
theorem glBody_box {X : Tree} {n k : Nat} (hX : GBox glCert glVerdict n k X) :
    GBox glCert glVerdict n k (glBody X) := by
  intro a r ha hw
  obtain ⟨n', k', h1, h2, l1, l2⟩ := hw
  cases a with
  | leaf =>
    unfold glBody at h1
    cases h1 with
    | tleaf =>
      intro h
      simp [Tree.tt] at h
  | stem u =>
    obtain ⟨n'', h1', rfl⟩ := glBody_stem_disp.1 h1
    exact hX u r ha ⟨n'', k', h1', glBody_stem_ds.1 h2, by omega, l2⟩
  | fork p q =>
    obtain ⟨P, J, d, e⟩ := ha
    have hr := (glBody_code_eval X P J d).evalD
    rw [← e] at hr
    have er := h1.evalD.det hr
    subst er
    intro h
    exact ⟨P, J, d, e, check_sound d (gtBool_eq_tt h)⟩

/-- **The reflective checker is sound at every grade** (`glob_all`): every
certificate it accepts within any budget, under any number of marks, claims a
derivable judgement. -/
theorem glR_sound (N K : Nat) : GBox glCert glVerdict N K glR :=
  glob_all glStep_notK (fun _ _ X hX => ⟨glBody X, (glStep_eval X).evalD, glBody_box hX⟩) N K

/-- What an acceptance of a marked code gives. -/
theorem glR_accepts {P : Pres} {J : Judgement} {d : Deriv} {m N K : Nat}
    (h : Within N K glR (glMark m (gtEnc P J d)) Tree.tt) : Derivable P J := by
  have hc : glCert (glMark m (gtEnc P J d)) := by rw [glCert_mark]; exact glCert_code P J d
  have := glR_sound N K _ _ hc h rfl
  rw [glClaim_mark] at this
  exact glClaim_code this

/-! ## The exact price of a mark -/

theorem glR_unfold_disp {a r : Tree} {n : Nat} :
    Tree.EvalDisp glR a r n ↔ ∃ n2, Tree.EvalDisp (glBody glR) a r n2 ∧ n = n2 + 21 := by
  unfold glR
  rw [fixD_disp_iff glStep_notK]
  constructor
  · rintro ⟨G, n1, n2, hG, h2, rfl⟩
    obtain ⟨e1, e2⟩ := hG.det (glStep_disp (fixD glStep))
    subst e1 e2
    exact ⟨n2, h2, by rw [glBody_dStep]; omega⟩
  · rintro ⟨n2, h2, rfl⟩
    exact ⟨_, 2, n2, glStep_disp _, h2, by rw [glBody_dStep]; omega⟩

theorem glR_unfold_ds {a r : Tree} {k : Nat} :
    Tree.EvalDS glR a r k ↔ ∃ k2, Tree.EvalDS (glBody glR) a r k2 ∧ k = k2 + 21 := by
  unfold glR
  rw [fixD_ds_iff glStep_notK]
  constructor
  · rintro ⟨G, k1, k2, hG, h2, rfl⟩
    obtain ⟨e1, e2⟩ := hG.det (glStep_ds (fixD glStep))
    subst e1 e2
    exact ⟨k2, h2, by rw [glBody_dCopy]; omega⟩
  · rintro ⟨k2, h2, rfl⟩
    exact ⟨_, 2, k2, glStep_ds _, h2, by rw [glBody_dCopy]; omega⟩

theorem glR_stem_disp {u r : Tree} {n : Nat} :
    Tree.EvalDisp glR (.stem u) r n ↔ ∃ n', Tree.EvalDisp glR u r n' ∧ n = n' + 22 := by
  constructor
  · intro h
    obtain ⟨n2, h2, rfl⟩ := glR_unfold_disp.1 h
    obtain ⟨n', h', rfl⟩ := glBody_stem_disp.1 h2
    exact ⟨n', h', by omega⟩
  · rintro ⟨n', h', rfl⟩
    exact glR_unfold_disp.2 ⟨n' + 1, glBody_stem_disp.2 ⟨n', h', rfl⟩, by omega⟩

theorem glR_stem_ds {u r : Tree} {k : Nat} :
    Tree.EvalDS glR (.stem u) r k ↔ ∃ k', Tree.EvalDS glR u r k' ∧ k = k' + 21 := by
  constructor
  · intro h
    obtain ⟨k2, h2, rfl⟩ := glR_unfold_ds.1 h
    exact ⟨k2, glBody_stem_ds.1 h2, rfl⟩
  · rintro ⟨k', h', rfl⟩
    exact glR_unfold_ds.2 ⟨k', glBody_stem_ds.2 h', rfl⟩

/-- **One mark is one grade down**: a marked certificate is accepted within
`(N, K)` iff the certificate inside is accepted within `(N - 22, K - 21)`. -/
theorem glR_stem_within {u r : Tree} {N K : Nat} :
    Within N K glR (.stem u) r ↔ 22 ≤ N ∧ 21 ≤ K ∧ Within (N - 22) (K - 21) glR u r := by
  constructor
  · rintro ⟨n, k, h1, h2, l1, l2⟩
    obtain ⟨n', h1', rfl⟩ := glR_stem_disp.1 h1
    obtain ⟨k', h2', rfl⟩ := glR_stem_ds.1 h2
    exact ⟨by omega, by omega, n', k', h1', h2', by omega, by omega⟩
  · rintro ⟨l1, l2, n', k', h1, h2, l3, l4⟩
    exact ⟨n' + 22, k' + 21, glR_stem_disp.2 ⟨n', h1, rfl⟩, glR_stem_ds.2 ⟨k', h2, rfl⟩,
      by omega, by omega⟩

/-- **The tower of marks**: `m` marks cost exactly `22m` steps and `21m`
copies. -/
theorem glR_tower {a r : Tree} : ∀ (m : Nat) {N K : Nat},
    Within N K glR (glMark m a) r ↔
      22 * m ≤ N ∧ 21 * m ≤ K ∧ Within (N - 22 * m) (K - 21 * m) glR a r
  | 0, N, K => by simp [glMark]
  | m + 1, N, K => by
    rw [show glMark (m + 1) a = .stem (glMark m a) from rfl, glR_stem_within, glR_tower m,
      show N - 22 - 22 * m = N - 22 * (m + 1) by omega,
      show K - 21 - 21 * m = K - 21 * (m + 1) by omega]
    constructor
    · rintro ⟨_, _, _, _, h⟩
      exact ⟨by omega, by omega, h⟩
    · rintro ⟨_, _, h⟩
      exact ⟨by omega, by omega, by omega, by omega, h⟩

/-! ## What the reflective checker accepts -/

/-- On a plain code `glR` gives the checker's verdict, at some budget. -/
theorem glR_code (P : Pres) (J : Judgement) (d : Deriv) :
    ∃ N K, Within N K glR (gtEnc P J d) (gtBool (check P J d)) := by
  have hD := (glBody_code_eval glR P J d).evalD
  obtain ⟨n, hn⟩ := hD.disp
  obtain ⟨k, hk⟩ := hD.copies
  exact ⟨n + 21, k + 21, n + 21, k + 21, glR_unfold_disp.2 ⟨n, hn, rfl⟩,
    glR_unfold_ds.2 ⟨k, hk, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩

/-- Every valid certificate is accepted at some budget. -/
theorem glR_complete {P : Pres} {J : Judgement} {d : Deriv} (hc : check P J d = true) (m : Nat) :
    ∃ N K, Within N K glR (glMark m (gtEnc P J d)) Tree.tt := by
  obtain ⟨N, K, hw⟩ := glR_code P J d
  rw [hc] at hw
  refine ⟨N + 22 * m, K + 21 * m, (glR_tower m).2 ⟨by omega, by omega, ?_⟩⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact hw

/-- **`glR` accepts a marked code, at some budget, iff `check` accepts its
derivation.** -/
theorem glR_accepts_iff {P : Pres} {J : Judgement} {d : Deriv} (m : Nat) :
    (∃ N K, Within N K glR (glMark m (gtEnc P J d)) Tree.tt) ↔ check P J d = true := by
  constructor
  · rintro ⟨N, K, hw⟩
    obtain ⟨-, -, n, k, h1, -, -, -⟩ := (glR_tower m).1 hw
    obtain ⟨N', K', n', k', h1', -, -, -⟩ := glR_code P J d
    exact gtBool_eq_tt ((h1.det h1').1).symm
  · intro hc
    exact glR_complete hc m

/-! ## Total self-trust fails at every grade -/

/-- A valid certificate: `⊢ [] tele` in the theory of monoids. -/
def glC0 : Tree := gtEnc Mon.pres (.tele [] []) .teleNil

theorem glC0_valid : glValid glC0 := ⟨Mon.pres, .tele [] [], .teleNil, rfl, rfl⟩

/-- **The total box fails for the reflective checker at every grade**: no
budget `(N, K)` accepts every valid certificate, since `N + 1` marks already
cost more than `N` steps. Every valid certificate is accepted at *some*
budget (`glR_complete`); none suffices for all. -/
theorem glR_total_fails (N K : Nat) : ¬ TBox glValid (fun _ r => r = Tree.tt) N K glR := by
  intro h
  obtain ⟨r, hw, -⟩ := h (glMark (N + 1) glC0) (by rw [glValid_mark]; exact glC0_valid)
  have := ((glR_tower (N + 1)).1 hw).1
  omega

/-- **`tbox_lob_fails` for certificates.** The checker that trusts itself
totally, accepting a certificate when it accepts it (the fixed point of the
identity): the identity preserves the total box at every grade, the fixed
point is total at no grade, and it is partially sound at every grade. -/
theorem gl_selfTrust :
    (∀ n k X, TBox glValid (fun _ r => r = Tree.tt) n k X →
      ∃ G, Tree.EvalD idL X G ∧ TBox glValid (fun _ r => r = Tree.tt) n k G)
    ∧ (∀ N K, ¬ TBox glValid (fun _ r => r = Tree.tt) N K (fixD idL))
    ∧ (∀ N K, GBox glCert glVerdict N K (fixD idL)) := by
  refine ⟨fun n k X h => ⟨X, (idL_eval X).evalD, h⟩, fun N K h => ?_, fun N K => ?_⟩
  · obtain ⟨r, ⟨n', _, h1, _⟩, _⟩ := h glC0 glC0_valid
    exact fixD_idL_diverges n' _ _ h1
  · exact glob_all rfl (fun _ _ X hX => ⟨X, (idL_eval X).evalD, hX⟩) N K

end Gat
end TreeCalculus

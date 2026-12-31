/-
# The GAT checker, run reversibly

`GatRun`'s tree `gxCheckT` checks derivations of every GAT: on the code
`gtEnc P J d` of a presentation, a judgement and a derivation it returns `tt` or
`ff` (`gxCheckT_spec`). Tree calculus erases as it runs, through K and triage, so
the verdict does not determine the input. `RevTCHost` runs every tree calculus
program inside the nine-rule reversible calculus of `RevTCCore` with a history of
what was erased (`rhTC`). This module instantiates the host at the checker and
states the results at the level of GATs.

**The reversible checker.** `gvCheck` first pushes `gxCheckT` onto its input and
then runs the host, so on a code it returns the verdict and the history:
`code ↦ (verdict, H)` (`gvCheck_iff`). It has an output on every code
(`gvCheck_total`); it accepts exactly the derivations `check` accepts
(`gvCheck_accept_iff`), and a judgement is derivable exactly when some code has an
accepting reversible run (`gv_derivable_iff`). The same tree with its outer marker
flipped, `rtcRev gvCheck`, runs the checker backwards: from the verdict and the
history it returns the code and nothing else (`gvCheck_back`). So an accepting run
can be undone, and undoing it gives back the theory, the judgement and the
derivation (`gvRecover`): any code the backward run produces from `(tt, H)` is a
code of a derivation that the checker accepts, and it is the one that was run.

**Histories as certificates.** For accepting runs the verdict is always `tt`, so
the history alone determines the input: two accepting runs with the same history
check the same `(P, J, d)` (`gvCert_inj`), and the input determines the history
(`gvCert_det`). The accepting histories are thus in bijection with the accepted
triples, and an accepting history is a certificate of derivability that can be
checked by running a tree backwards (`gvCert_sound`: if the backward run from
`(tt, H)` reaches a code `gtEnc P J d`, then `Derivable P J`). `GatRevCert`
compares the number of records of a history with the derivation.

**Bennett's form.** `gvBennett` computes, copies the verdict and uncomputes:
`code ↦ (verdict, code)`, with no history left over (`gvBennett_iff`,
`gvBennett_code`). Run backwards it consumes a verdict: `(r, code) ↦ code`
exactly when `r` is the checker's verdict on the code (`gvBennett_back`), so it
fails on a wrong verdict. Derivability is the existence of a code that the
garbage-free reversible checker maps to `(tt, code)` (`gv_derivable_iff_bennett`).

The presentation checker `gxPresT` is run the same way (`gvPres_iff`,
`gv_wf_iff`, `gvPres_back`).

* `gvHost`, **`gvHost_iff`**, `gvHost_back`, `gvHostB`, **`gvHostB_iff`**
                                  the host with a fixed program `t` pushed first:
                                  `RtcRun (gvHost t) x y ↔ ∃ r hs, RhEval t x r hs ∧
                                  y = (r, rhHist hs)`, and Bennett's form
                                  `RtcRun (gvHostB t) x y ↔ ∃ r, Eval t x r ∧ y = (r, x)`
* `gvCheck`, **`gvCheck_iff`**    **`RtcRun gvCheck (gtEnc P J d) y ↔ ∃ hs, RhEval gxCheckT
                                  (gtEnc P J d) (gtBool (check P J d)) hs ∧
                                  y = (gtBool (check P J d), rhHist hs)`**
* `gvCheck_total`, **`gvCheck_accept_iff`**, **`gv_derivable_iff`**
                                  **`Derivable P J ↔ ∃ d H, RtcRun gvCheck (gtEnc P J d) (tt, H)`**
* **`gvCheck_back`**              **`RtcRun gvCheck (gtEnc P J d) y →
                                  (RtcRun (rtcRev gvCheck) y w ↔ w = gtEnc P J d)`**
* **`gvRecover`**, `gvCert_sound`, **`gvCert_inj`**, `gvCert_det`
                                  backward runs recover `(P, J, d)`; accepting histories are
                                  injective certificates
* `gvBennett`, **`gvBennett_code`**, **`gvBennett_back`**, `gv_derivable_iff_bennett`
                                  **`RtcRun gvBennett (gtEnc P J d) y ↔ y = (gtBool (check P J d),
                                  gtEnc P J d)`**
* `gvPres`, `gvPres_iff`, `gv_wf_iff`, `gvPres_back`   the same for presentations
* `gvCheck_teleNil`, `gvCheck_wrong`   an accepting and a rejecting reversible run

**Not proved here.**

* All of this is `RevTCHost` instantiated: the reversibility, the recovery and the
  injectivity come from `rtcRun_inj` and `gtEnc_injective`, not from anything
  specific to GATs. The point is the GAT-level reading, not new mathematics.
* Nothing is said about inputs that are not codes (they are run, and recovered,
  but the verdict means nothing).
* The history is large: it keeps every argument K erases and both dropped branches of
  every triage, and these are pieces of the 777,984-node checker tree. No claim is made
  that it is a small certificate; `GatRevCert` bounds the number of its records, not its
  size as a tree. It is not a derivation in any proof system, only a trace that
  determines one.
* The runs here are proved, not executed; `GatRevCost` computes the cost of the
  accepting run on `teleNil` from a proved formula.

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.GatRun
import TreeCalculus.RevTCHost

namespace TreeCalculus
namespace Gat
open RevTC
open Examples

/-! ## A fixed program, hosted -/

/-- Push the program `t`, then run the host: `x ↦ (t x, history)`. -/
def gvHost (t : Tree) : Tree := rtcSeq (rtcPush t) rhTC

/-- **A fixed program, run reversibly with its history.** -/
theorem gvHost_iff (t x y : Tree) :
    RtcRun (gvHost t) x y ↔ ∃ r hs, RhEval t x r hs ∧ y = Tree.fork r (rhHist hs) := by
  rw [gvHost, rtcRun_seq_iff]
  constructor
  · rintro ⟨_, h₀, h⟩
    rw [rtcRun_push_iff] at h₀; subst h₀
    exact (rhTC_iff t x y).mp h
  · intro h
    exact ⟨_, rtcRun_push_iff.mpr rfl, (rhTC_iff t x y).mpr h⟩

theorem gvHost_of {t x r : Tree} {hs : List Tree} (h : RhEval t x r hs) :
    RtcRun (gvHost t) x (Tree.fork r (rhHist hs)) :=
  (gvHost_iff t x _).mpr ⟨r, hs, h, rfl⟩

/-- **Backwards, the hosted program returns its input.** -/
theorem gvHost_back {t x y w : Tree} (h : RtcRun (gvHost t) x y) :
    RtcRun (rtcRev (gvHost t)) y w ↔ w = x := by
  rw [rtcRun_rev_iff]
  exact ⟨fun h' => rtcRun_inj h h', fun e => e ▸ h⟩

/-- Bennett's form for a fixed program: push `t`, compute–copy–uncompute, pop `t`. -/
def gvHostB (t : Tree) : Tree :=
  rtcSeq (rtcPush t) (rtcSeq rhBennett (rhR (rtcPop t)))

/-- **A fixed program, reversibly and without garbage**: `x ↦ (t x, x)`. -/
theorem gvHostB_iff (t x y : Tree) :
    RtcRun (gvHostB t) x y ↔ ∃ r, Tree.Eval t x r ∧ y = Tree.fork r x := by
  constructor
  · intro h
    obtain ⟨y₁, h₁, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h₁; subst h₁
    obtain ⟨y₂, h₂, h₃⟩ := rtcRun_seq_iff.mp h
    obtain ⟨r, e, rfl⟩ := (rhBennett_iff t x y₂).mp h₂
    rw [rhR, rtcRun_on_fork] at h₃
    obtain ⟨p', q', hp, hq, rfl⟩ := h₃
    rw [rtcRun_id_iff] at hp
    rw [rtcRun_pop_iff] at hq
    subst hp
    injection hq with _ hq
    subst hq
    exact ⟨_, e, rfl⟩
  · rintro ⟨r, e, rfl⟩
    exact (rtcRun_push_iff.mpr rfl).seq (((rhBennett_iff t x _).mpr ⟨r, e, rfl⟩).seq
      (rtcRun_on_fork.mpr ⟨_, _, rtcRun_id_iff.mpr rfl, rtcRun_pop_iff.mpr rfl, rfl⟩))

/-! ## The checker, reversibly -/

/-- **The reversible GAT checker**: `code ↦ (verdict, history)`. -/
def gvCheck : Tree := gvHost gxCheckT

/-- **The reversible checker on codes.** It returns the checker's verdict and the
history of the run. -/
theorem gvCheck_iff (P : Pres) (J : Judgement) (d : Deriv) (y : Tree) :
    RtcRun gvCheck (gtEnc P J d) y ↔
      ∃ hs, RhEval gxCheckT (gtEnc P J d) (gtBool (check P J d)) hs ∧
        y = Tree.fork (gtBool (check P J d)) (rhHist hs) := by
  rw [gvCheck, gvHost_iff]
  constructor
  · rintro ⟨r, hs, e, rfl⟩
    have := (gxCheckT_spec P J d r).mp e.eval
    subst this
    exact ⟨hs, e, rfl⟩
  · rintro ⟨hs, e, rfl⟩
    exact ⟨_, hs, e, rfl⟩

/-- The reversible checker has an output on every code. -/
theorem gvCheck_total (P : Pres) (J : Judgement) (d : Deriv) :
    ∃ H, RtcRun gvCheck (gtEnc P J d) (Tree.fork (gtBool (check P J d)) H) := by
  obtain ⟨hs, e⟩ := rhEval_of_eval (gxCheckT_total P J d)
  exact ⟨_, (gvCheck_iff P J d _).mpr ⟨hs, e, rfl⟩⟩

/-- Its output has the verdict on the left. -/
theorem gvCheck_verdict {P : Pres} {J : Judgement} {d : Deriv} {r H : Tree}
    (h : RtcRun gvCheck (gtEnc P J d) (Tree.fork r H)) : r = gtBool (check P J d) := by
  obtain ⟨hs, -, e⟩ := (gvCheck_iff P J d _).mp h
  cases e; rfl

/-- **The reversible checker accepts exactly what `check` accepts.** -/
theorem gvCheck_accept_iff (P : Pres) (J : Judgement) (d : Deriv) :
    (∃ H, RtcRun gvCheck (gtEnc P J d) (Tree.fork Tree.tt H)) ↔ check P J d = true := by
  constructor
  · rintro ⟨H, h⟩
    have e := gvCheck_verdict h
    cases hc : check P J d
    · simp [hc, gtBool, Tree.tt] at e
    · rfl
  · intro hc
    obtain ⟨H, h⟩ := gvCheck_total P J d
    rw [hc] at h
    exact ⟨H, h⟩

/-- **Derivability is an accepting reversible run.** -/
theorem gv_derivable_iff {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ d H, RtcRun gvCheck (gtEnc P J d) (Tree.fork Tree.tt H) := by
  rw [derivable_iff_check]
  exact ⟨fun ⟨d, hd⟩ => ⟨d, (gvCheck_accept_iff P J d).mpr hd⟩,
    fun ⟨d, hd⟩ => ⟨d, (gvCheck_accept_iff P J d).mp hd⟩⟩

/-- **Running the checker backwards.** From the verdict and the history, the reversed
tree returns the code, and nothing else. -/
theorem gvCheck_back {P : Pres} {J : Judgement} {d : Deriv} {y : Tree}
    (h : RtcRun gvCheck (gtEnc P J d) y) (w : Tree) :
    RtcRun (rtcRev gvCheck) y w ↔ w = gtEnc P J d :=
  gvHost_back h

/-- **Recovery.** Undoing an accepting run gives back the presentation, the judgement
and the derivation: if the backward run from `(tt, H)` reaches the code of
`(P', J', d')`, that is the triple that was run. -/
theorem gvRecover {P P' : Pres} {J J' : Judgement} {d d' : Deriv} {H : Tree}
    (h : RtcRun gvCheck (gtEnc P J d) (Tree.fork Tree.tt H))
    (h' : RtcRun (rtcRev gvCheck) (Tree.fork Tree.tt H) (gtEnc P' J' d')) :
    P' = P ∧ J' = J ∧ d' = d :=
  gtEnc_injective ((gvCheck_back h _).mp h')

/-- **Accepting histories are certificates.** If the backward run from `(tt, H)`
reaches a code, the coded derivation is accepted, so the judgement is derivable. -/
theorem gvCert_sound {P : Pres} {J : Judgement} {d : Deriv} {H : Tree}
    (h : RtcRun (rtcRev gvCheck) (Tree.fork Tree.tt H) (gtEnc P J d)) :
    check P J d = true ∧ Derivable P J := by
  have hc := (gvCheck_accept_iff P J d).mp ⟨H, rtcRun_rev_iff.mp h⟩
  exact ⟨hc, check_sound d hc⟩

/-- **An accepting history determines the derivation** (and the theory and the
judgement). -/
theorem gvCert_inj {P P' : Pres} {J J' : Judgement} {d d' : Deriv} {H : Tree}
    (h : RtcRun gvCheck (gtEnc P J d) (Tree.fork Tree.tt H))
    (h' : RtcRun gvCheck (gtEnc P' J' d') (Tree.fork Tree.tt H)) :
    P' = P ∧ J' = J ∧ d' = d :=
  gtEnc_injective (rtcRun_inj h h')

/-- The input determines the history. -/
theorem gvCert_det {P : Pres} {J : Judgement} {d : Deriv} {y y' : Tree}
    (h : RtcRun gvCheck (gtEnc P J d) y) (h' : RtcRun gvCheck (gtEnc P J d) y') : y' = y :=
  rtcRun_det h h'

/-! ## Bennett's form: no history -/

/-- **The garbage-free reversible checker**: `code ↦ (verdict, code)`. -/
def gvBennett : Tree := gvHostB gxCheckT

/-- **The garbage-free reversible checker on codes.** -/
theorem gvBennett_code (P : Pres) (J : Judgement) (d : Deriv) (y : Tree) :
    RtcRun gvBennett (gtEnc P J d) y ↔ y = Tree.fork (gtBool (check P J d)) (gtEnc P J d) := by
  rw [gvBennett, gvHostB_iff]
  constructor
  · rintro ⟨r, e, rfl⟩
    rw [(gxCheckT_spec P J d r).mp e]
  · rintro rfl
    exact ⟨_, gxCheckT_total P J d, rfl⟩

/-- On any input, Bennett's form outputs the checker's result next to the input. -/
theorem gvBennett_iff (x y : Tree) :
    RtcRun gvBennett x y ↔ ∃ r, Tree.Eval gxCheckT x r ∧ y = Tree.fork r x :=
  gvHostB_iff gxCheckT x y

/-- **Backwards, Bennett's form consumes the verdict**: on `(r, code)` it returns the
code exactly when `r` is the checker's verdict, and fails otherwise. -/
theorem gvBennett_back (P : Pres) (J : Judgement) (d : Deriv) (r w : Tree) :
    RtcRun (rtcRev gvBennett) (Tree.fork r (gtEnc P J d)) w ↔
      r = gtBool (check P J d) ∧ w = gtEnc P J d := by
  rw [rtcRun_rev_iff, gvBennett_iff]
  constructor
  · rintro ⟨r', e, he⟩
    cases he
    exact ⟨(gxCheckT_spec P J d _).mp e, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, gxCheckT_total P J d, rfl⟩

/-- **Derivability, garbage-free**: some code is mapped to `(tt, code)`. -/
theorem gv_derivable_iff_bennett {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ d, RtcRun gvBennett (gtEnc P J d) (Tree.fork Tree.tt (gtEnc P J d)) := by
  rw [derivable_iff_check]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, (gvBennett_code P J d _).mpr ?_⟩
    rw [hd]; rfl
  · rintro ⟨d, h⟩
    refine ⟨d, ?_⟩
    have e := (gvBennett_code P J d _).mp h
    cases hc : check P J d
    · simp [hc, gtBool, Tree.tt] at e
    · rfl

/-! ## The presentation checker -/

/-- The reversible presentation checker: `code ↦ (verdict, history)`. -/
def gvPres : Tree := gvHost gxPresT

theorem gvPres_iff (P : Pres) (dss : List (List Deriv)) (y : Tree) :
    RtcRun gvPres (gtEncPres P dss) y ↔
      ∃ hs, RhEval gxPresT (gtEncPres P dss) (gtBool (checkPres P dss)) hs ∧
        y = Tree.fork (gtBool (checkPres P dss)) (rhHist hs) := by
  rw [gvPres, gvHost_iff]
  constructor
  · rintro ⟨r, hs, e, rfl⟩
    have := (gxPresT_spec P dss r).mp e.eval
    subst this
    exact ⟨hs, e, rfl⟩
  · rintro ⟨hs, e, rfl⟩
    exact ⟨_, hs, e, rfl⟩

/-- **A presentation is well formed exactly when some code has an accepting
reversible run.** -/
theorem gv_wf_iff {P : Pres} :
    P.WF ↔ ∃ dss H, RtcRun gvPres (gtEncPres P dss) (Tree.fork Tree.tt H) := by
  rw [wf_iff_gxPresT]
  constructor
  · rintro ⟨dss, h⟩
    obtain ⟨hs, e⟩ := rhEval_of_eval h
    exact ⟨dss, _, gvHost_of e⟩
  · rintro ⟨dss, H, h⟩
    obtain ⟨r, hs, e, he⟩ := (gvHost_iff _ _ _).mp h
    cases he
    exact ⟨dss, e.eval⟩

/-- Backwards, the presentation and its condition derivations come back. -/
theorem gvPres_back {P P' : Pres} {dss dss' : List (List Deriv)} {y : Tree}
    (h : RtcRun gvPres (gtEncPres P dss) y)
    (h' : RtcRun (rtcRev gvPres) y (gtEncPres P' dss')) : P' = P ∧ dss' = dss :=
  gtEncPres_injective ((gvHost_back h).mp h')

/-! ## Examples -/

/-- An accepting reversible run: `⊢ [] tele` in monoids. -/
theorem gvCheck_teleNil :
    ∃ H, RtcRun gvCheck (gtEnc Mon.pres (.tele [] []) .teleNil) (Tree.fork Tree.tt H) :=
  (gvCheck_accept_iff _ _ _).mpr (gxCheckT_tt.mp gxCheckT_teleNil_cost.eval)

/-- A rejecting reversible run: the left unit law offered for `e x = e`. -/
theorem gvCheck_wrong :
    ∃ H, RtcRun gvCheck
      (gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M) (axD Mon.pres [Mon.M] 3 [v 0]))
      (Tree.fork Tree.ff H) := by
  have := gvCheck_total Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M)
    (axD Mon.pres [Mon.M] 3 [v 0])
  rw [gxRun_wrong_check] at this
  exact this

end Gat
end TreeCalculus

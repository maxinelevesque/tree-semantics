/-
# Theory updates that can be undone

`GatUpd` turns the translation of derivations along a theory morphism `F : P → Q`
(`gmD`, `GatMorph`) into a runnable tree `guTransT`: on the code `guEncD P Q F ds J d`
it returns the code of the translated derivation (`guTransT_spec`). Its output is the
translated derivation alone, without `P`, `F` or the obligations `ds`, and no inverse
is given. Here the translation tree runs
inside the reversible calculus with the host of `RevTCHost`, as the checker does in
`GatRev`.

**Reversible transport.** `gvTrans` maps the code of `(P, Q, F, ds, J, d)` to the code
of the translated derivation and a history (`gvTrans_iff`, `gvTrans_total`). Running
it backwards from the translated derivation and the history gives back the source
presentation, the target, the morphism, its obligations, the judgement and the source
derivation, and nothing else (`gvTrans_undo`). In Bennett's form, `gvTransB`, the
history is gone and the input is kept instead: `input ↦ (translated, input)`
(`gvTransB_code`); backwards it accepts a claimed translation exactly when it is the
translation, and then returns the input (`gvTransB_back`).

**With the reversible checker.** If the reversible checker of `GatRev` accepts `d` in
`P` and the morphism is checked and regular (for scoped presentations, the hypotheses
of `gmD_ok`), it accepts the translated derivation in `Q` (`gvTrans_check`). So an
update of a theory can be applied to its derivations reversibly, checked reversibly in
the new theory, and undone.

* `gvTrans`, **`gvTrans_iff`**, `gvTrans_total`, **`gvTrans_undo`**
                                  **`RtcRun gvTrans (guEncD P Q F ds J d) (e, H) →
                                  RtcRun (rtcRev gvTrans) (e, H) (guEncD P' Q' F' ds' J' d') →
                                  P' = P ∧ Q' = Q ∧ F' = F ∧ ds' = ds ∧ J' = J ∧ d' = d`**
* `gvTransB`, **`gvTransB_code`**, **`gvTransB_back`**   Bennett's form
* **`gvTrans_check`**             reversible checking survives the reversible update
* `gvTrans_unitMid`               Mon → Grp on `Mon.unitMid`, reversibly

**Not proved here.** As in `GatRev`, this is the host instantiated; undoing comes from
`rtcRun_inj` and `guEncD_injective`. No cost is computed: `GatRevCost`'s theorem
`gvHost_cost_bounds` applies to `guTransT` as to any program (between 1915 and 7668 rule
applications per tree calculus step, plus 2901), but the translation's own tree
calculus cost is only measured in `GatUpd`, not bounded. It is not shown that the
translation loses information (that two inputs have the same output), so it is not
shown that the history, or the kept input of Bennett's form, is needed.

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.GatRev
import TreeCalculus.GatUpd

namespace TreeCalculus
namespace Gat
open RevTC
open Examples

/-- **Reversible transport**: the code of `(P, Q, F, ds, J, d)` goes to the code of the
translated derivation and a history. -/
def gvTrans : Tree := gvHost guTransT

theorem gvTrans_iff (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv)
    (y : Tree) :
    RtcRun gvTrans (guEncD P Q F ds J d) y ↔
      ∃ hs, RhEval guTransT (guEncD P Q F ds J d) (gtDeriv (gmD P Q F ds J d)) hs ∧
        y = Tree.fork (gtDeriv (gmD P Q F ds J d)) (rhHist hs) := by
  rw [gvTrans, gvHost_iff]
  constructor
  · rintro ⟨r, hs, e, rfl⟩
    have := (guTransT_spec P Q F ds J d r).mp e.eval
    subst this
    exact ⟨hs, e, rfl⟩
  · rintro ⟨hs, e, rfl⟩
    exact ⟨_, hs, e, rfl⟩

/-- Reversible transport has an output on every code. -/
theorem gvTrans_total (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv) :
    ∃ H, RtcRun gvTrans (guEncD P Q F ds J d) (Tree.fork (gtDeriv (gmD P Q F ds J d)) H) := by
  obtain ⟨hs, e⟩ := rhEval_of_eval ((guTransT_spec P Q F ds J d _).mpr rfl)
  exact ⟨_, (gvTrans_iff P Q F ds J d _).mpr ⟨hs, e, rfl⟩⟩

/-- **Undoing an update.** From the translated derivation and the history, the backward
run returns the whole source: presentations, morphism, obligations, judgement and
derivation. -/
theorem gvTrans_undo {P Q P' Q' : Pres} {F F' : GmMorph} {ds ds' : List Deriv}
    {J J' : Judgement} {d d' : Deriv} {e H : Tree}
    (h : RtcRun gvTrans (guEncD P Q F ds J d) (Tree.fork e H))
    (h' : RtcRun (rtcRev gvTrans) (Tree.fork e H) (guEncD P' Q' F' ds' J' d')) :
    P' = P ∧ Q' = Q ∧ F' = F ∧ ds' = ds ∧ J' = J ∧ d' = d := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ := guEncD_injective ((gvHost_back h).mp h')
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- Bennett's form of reversible transport: `input ↦ (translated, input)`. -/
def gvTransB : Tree := gvHostB guTransT

theorem gvTransB_code (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv)
    (y : Tree) :
    RtcRun gvTransB (guEncD P Q F ds J d) y ↔
      y = Tree.fork (gtDeriv (gmD P Q F ds J d)) (guEncD P Q F ds J d) := by
  rw [gvTransB, gvHostB_iff]
  constructor
  · rintro ⟨r, e, rfl⟩
    rw [(guTransT_spec P Q F ds J d r).mp e]
  · rintro rfl
    exact ⟨_, (guTransT_spec P Q F ds J d _).mpr rfl, rfl⟩

/-- **Backwards, Bennett's form checks a claimed translation**: on `(e, input)` it
returns the input exactly when `e` is the translation. -/
theorem gvTransB_back (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv)
    (e w : Tree) :
    RtcRun (rtcRev gvTransB) (Tree.fork e (guEncD P Q F ds J d)) w ↔
      e = gtDeriv (gmD P Q F ds J d) ∧ w = guEncD P Q F ds J d := by
  rw [rtcRun_rev_iff, gvTransB, gvHostB_iff]
  constructor
  · rintro ⟨r, ev, he⟩
    cases he
    exact ⟨(guTransT_spec P Q F ds J d _).mp ev, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (guTransT_spec P Q F ds J d _).mpr rfl, rfl⟩

/-- **Reversible checking survives the reversible update.** For scoped presentations,
a checked and regular morphism, and a judgement outside `args`/`argsEq` (or with
`gmArgsOK`), if the reversible checker accepts `d` in `P`, it accepts in `Q` the
derivation that reversible transport outputs. -/
theorem gvTrans_check {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement} {d : Deriv}
    {H : Tree} (hP : P.scoped = true) (hQ : Q.scoped = true) (hc : gmCheck P Q F ds = true)
    (hr : gmRegular P ds = true) (hJ : gmArgsOK J)
    (hd : RtcRun gvCheck (gtEnc P J d) (Tree.fork Tree.tt H)) :
    ∃ H', RtcRun gvCheck (gtEnc Q (gmJ F J) (gmD P Q F ds J d)) (Tree.fork Tree.tt H') :=
  (gvCheck_accept_iff _ _ _).mpr
    (gmD_ok hP hQ hc hr d ((gvCheck_accept_iff P J d).mp ⟨H, hd⟩) hJ)

/-- Mon → Grp transports `Mon.unitMid` reversibly, and undoing it gives back the source. -/
theorem gvTrans_unitMid :
    ∃ H, RtcRun gvTrans
      (guEncD Mon.pres GmExamples.Grp.pres GmExamples.Grp.incl GmExamples.Grp.inclD
        GmExamples.Grp.unitMidJ Mon.unitMid)
      (Tree.fork (gtDeriv (gmD Mon.pres GmExamples.Grp.pres GmExamples.Grp.incl
        GmExamples.Grp.inclD GmExamples.Grp.unitMidJ Mon.unitMid)) H) :=
  gvTrans_total _ _ _ _ _ _

end Gat
end TreeCalculus

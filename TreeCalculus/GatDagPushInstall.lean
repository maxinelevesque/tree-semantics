/-
# Actual checked installation and a compiled finite-update runner

The runtime builder constructs the literal decision procedure from the
validated compact graph and request. The installer calls the unchanged
whole-graph checker before storing this code and the exact retained wire.
Rejection returns the entire old state unchanged. A compiled recursive loop
consumes successive raw update candidates, with no assumed correctness field
and no host-only replacement of executable state.

Not proved here. This is a fixed admission kernel; installed procedures cannot
replace its checker, guard or default. Malformed history suffixes stop at the
current state. Costs are actual finite runs, not yet a history polynomial.
-/
import TreeCalculus.GatDagPushProcedure

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-! Small FO expressions construct the actual combinator syntax. -/

def gdpCompCode (h g : Tree.FO) : Tree.FO := .fork (.stem (.fork .leaf h)) g

def gdpSelectCode (left right : Tree.FO) : Tree.FO :=
  .fork (.fork right (.fork .leaf left)) (.fork .leaf (.fork .leaf right))

def gdpDecisionCode (d : Tree) (key payload : Tree.FO) : Tree.FO :=
  .fork (.stem (gdpCompCode
    (gdpSelectCode
      (gdpCompCode (Tree.quoteFO r15DagInterpreterT) (.fork .leaf payload))
      (.fork .leaf (Tree.quoteFO d)))
    (gdpCompCode (Tree.quoteFO gdpEqOnlyT)
      (.fork (.stem (.fork .leaf (.stem key))) (Tree.quoteFO gtiI)))))
    (Tree.quoteFO gtiI)

theorem gdpDecisionCode_run {P : List Tree.FO} {env : List Tree}
    {key payload : Tree.FO} {k p : Tree} (d : Tree)
    (hk : Tree.Run P env key k) (hp : Tree.Run P env payload p) :
    Tree.Run P env (gdpDecisionCode d key payload) (gdpDecisionT d k p) := by
  unfold gdpDecisionCode gdpCompCode gdpSelectCode gdpDecisionT gdpDecisionSelectT
    gdpStoredCallT gdpMatchT gdpKeyPairT gfbComp r15DagSelect
  repeat first | exact hk | exact hp | exact Tree.quoteFO_run _ _ _ | gpw_nav

/-- Unchecked construction is kept separate from admission. Only the checked
branch of the installer may store its output. -/
def gdpPack (d : Tree) : Tree → Tree
  | raw@(.fork (.fork _ (.fork root code)) request@(.fork _ _)) =>
    .fork (gdpDecisionT d request (.fork (.stem root) (.fork code root))) raw
  | _ => .leaf

def gdpPackF (d : Tree) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 4) .leaf .leaf
          (.fork (gdpDecisionCode d (.var 6)
            (.fork (.stem (.var 3)) (.fork (.var 2) (.var 3)))) (.var 8)))))

def gdpInstall (Ax G d old candidate : Tree) : Tree :=
  if gdpCheckB Ax G candidate then gdpPack d candidate else old

def gdpInstallRaw (Ax G d : Tree) : Tree → Tree
  | .fork old candidate => gdpInstall Ax G d old candidate
  | _ => .leaf

def gdpInstallF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 29 (.var 0)) (.var 1) (.call 31 (.var 1)) .leaf)

/-- Malformed stem suffixes stop safely; every fork head is a fresh raw
certificate checked under the same external kernel. -/
def gdpUpdates (Ax G d : Tree) (state : Tree) : Tree → Tree
  | .leaf => state
  | .stem _ => state
  | .fork candidate rest => gdpUpdates Ax G d (gdpInstall Ax G d state candidate) rest

def gdpUpdatesRaw (Ax G d : Tree) : Tree → Tree
  | .fork state history => gdpUpdates Ax G d state history
  | _ => .leaf

def gdpUpdatesF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.var 1) (.var 2)
      (.call 33 (.fork (.call 32 (.fork (.var 3) (.var 1))) (.var 0))))

def gdpInstallProgram (Ax G d : Tree) : List Tree.FO :=
  gdpProgram Ax G ++ [gdpPackF d, gdpInstallF, gdpUpdatesF]

theorem gdpInstallOld_agree (Ax G d : Tree) {f : Nat} {body : Tree.FO}
    (h : (gdpProgram Ax G)[f]? = some body) :
    (gdpInstallProgram Ax G d)[f]? = some body := by
  unfold gdpInstallProgram
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem gdpInstallOld (Ax G d : Tree) {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run (gdpProgram Ax G) env e r) :
    Tree.Run (gdpInstallProgram Ax G d) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (gdpInstallOld_agree Ax G d hf) ib

theorem gdpPack_framed (Ax G d H root code requested x : Tree) :
    Tree.Run (gdpInstallProgram Ax G d)
      [.fork (.fork H (.fork root code)) (.fork requested x)] (gdpPackF d)
      (gdpPack d (.fork (.fork H (.fork root code)) (.fork requested x))) := by
  unfold gdpPack gdpPackF
  repeat first | apply gdpDecisionCode_run | gpw_nav

theorem gdpPack_run (Ax G d raw : Tree) :
    Tree.Run (gdpInstallProgram Ax G d) [raw] (gdpPackF d) (gdpPack d raw) := by
  rcases raw with _ | _ | ⟨_ | _ | ⟨H, _ | _ | ⟨root, code⟩⟩,
    _ | _ | ⟨requested, x⟩⟩
  all_goals first
    | exact gdpPack_framed _ _ _ _ _ _ _ _
    | (unfold gdpPack gdpPackF; repeat gpw_nav)

theorem gdpInstall_framed (Ax G d old candidate : Tree) :
    Tree.Run (gdpInstallProgram Ax G d) [.fork old candidate] gdpInstallF
      (gdpInstall Ax G d old candidate) := by
  have hc := gdpInstallOld Ax G d (gdpCheck_run Ax G candidate)
  have hp := gdpPack_run Ax G d candidate
  cases hb : gdpCheckB Ax G candidate with
  | false =>
    rw [hb] at hc
    simp only [gdpInstall, hb, Bool.false_eq_true, ite_false]
    unfold gdpInstallF
    repeat gpw_nav
    gpw_call hc
    repeat gpw_nav
  | true =>
    rw [hb] at hc
    simp only [gdpInstall, hb, ite_true]
    unfold gdpInstallF
    repeat gpw_nav
    gpw_call hc
    repeat gpw_nav

theorem gdpInstall_run (Ax G d raw : Tree) :
    Tree.Run (gdpInstallProgram Ax G d) [raw] gdpInstallF (gdpInstallRaw Ax G d raw) := by
  cases raw with
  | leaf => unfold gdpInstallRaw gdpInstallF; repeat gpw_nav
  | stem _ => unfold gdpInstallRaw gdpInstallF; repeat gpw_nav
  | fork old candidate => exact gdpInstall_framed Ax G d old candidate

theorem gdpUpdates_framed (Ax G d state history : Tree) :
    Tree.Run (gdpInstallProgram Ax G d) [.fork state history] gdpUpdatesF
      (gdpUpdates Ax G d state history) := by
  induction history generalizing state with
  | leaf => unfold gdpUpdates gdpUpdatesF; repeat gpw_nav
  | stem _ _ => unfold gdpUpdates gdpUpdatesF; repeat gpw_nav
  | fork candidate rest _ ih =>
    have hi := gdpInstall_framed Ax G d state candidate
    have hr := ih (gdpInstall Ax G d state candidate)
    unfold gdpUpdates gdpUpdatesF
    repeat gpw_nav

theorem gdpUpdates_run (Ax G d raw : Tree) :
    Tree.Run (gdpInstallProgram Ax G d) [raw] gdpUpdatesF (gdpUpdatesRaw Ax G d raw) := by
  cases raw with
  | leaf => unfold gdpUpdatesRaw gdpUpdatesF; repeat gpw_nav
  | stem _ => unfold gdpUpdatesRaw gdpUpdatesF; repeat gpw_nav
  | fork state history => exact gdpUpdates_framed Ax G d state history

def gdpInstallT (Ax G d : Tree) : Tree := Tree.fxEntry (gdpInstallProgram Ax G d) 32

def gdpUpdatesT (Ax G d : Tree) : Tree := Tree.fxEntry (gdpInstallProgram Ax G d) 33

theorem gdpInstall_evalC (Ax G d old candidate : Tree) :
    ∃ steps, Tree.EvalC (gdpInstallT Ax G d) (.fork old candidate)
      (gdpInstall Ax G d old candidate) steps := by
  obtain ⟨k, weight, hc⟩ := Tree.gcRunC_of_run (gdpInstall_framed Ax G d old candidate)
  exact ⟨_, gcEntry_sim (show (gdpInstallProgram Ax G d)[32]? = some gdpInstallF from rfl) hc⟩

theorem gdpInstall_eval (Ax G d old candidate : Tree) :
    Tree.Eval (gdpInstallT Ax G d) (.fork old candidate)
      (gdpInstall Ax G d old candidate) :=
  (gdpInstall_evalC Ax G d old candidate).choose_spec.eval

/-- Exact returned bytes of the actual compiled installer. -/
theorem gdpInstall_all_spec (Ax G d old candidate result : Tree) :
    Tree.Eval (gdpInstallT Ax G d) (.fork old candidate) result ↔
      result = gdpInstall Ax G d old candidate := by
  constructor
  · intro h; exact h.det (gdpInstall_eval Ax G d old candidate)
  · rintro rfl; exact gdpInstall_eval Ax G d old candidate

theorem gdpUpdates_evalC (Ax G d state history : Tree) :
    ∃ steps, Tree.EvalC (gdpUpdatesT Ax G d) (.fork state history)
      (gdpUpdates Ax G d state history) steps := by
  obtain ⟨k, weight, hc⟩ := Tree.gcRunC_of_run (gdpUpdates_framed Ax G d state history)
  exact ⟨_, gcEntry_sim (show (gdpInstallProgram Ax G d)[33]? = some gdpUpdatesF from rfl) hc⟩

theorem gdpUpdates_eval (Ax G d state history : Tree) :
    Tree.Eval (gdpUpdatesT Ax G d) (.fork state history)
      (gdpUpdates Ax G d state history) :=
  (gdpUpdates_evalC Ax G d state history).choose_spec.eval

theorem gdpUpdates_all_spec (Ax G d state history result : Tree) :
    Tree.Eval (gdpUpdatesT Ax G d) (.fork state history) result ↔
      result = gdpUpdates Ax G d state history := by
  constructor
  · intro h; exact h.det (gdpUpdates_eval Ax G d state history)
  · rintro rfl; exact gdpUpdates_eval Ax G d state history

theorem gdpPack_wire (G d : Tree) (g : gdpGraph) (q : gdpRequest) :
    gdpPack d (gdpWire G g q) = gdpStoredState G d g q := rfl

theorem gdpInstall_accept {P : GtiSch} {G d old : Tree} {g : gdpGraph} {q : gdpRequest}
    (ha : gdpAccepted P G (gdpWire G g q)) :
    Tree.Eval (gdpInstallT P.Ax G d) (.fork old (gdpWire G g q))
      (gdpStoredState G d g q) := by
  have hc := (gdpCheckB_iff P G _).2 ha
  have he := gdpInstall_eval P.Ax G d old (gdpWire G g q)
  simpa only [gdpInstall, hc, ite_true, gdpPack_wire] using he

theorem gdpInstall_reject {Ax G d old candidate : Tree}
    (hc : gdpCheckB Ax G candidate = false) :
    Tree.Eval (gdpInstallT Ax G d) (.fork old candidate) old := by
  simpa only [gdpInstall, hc, Bool.false_eq_true, ite_false] using
    (gdpInstall_eval Ax G d old candidate)

end Gat
end TreeCalculus

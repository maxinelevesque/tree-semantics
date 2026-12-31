/-
# Actual compiled whole-graph admission and exact routing

The program extends the existing proof checker. It checks raw framing,
canonical chronological references, both branch arms, every seed, the entire
list suffix, the fixed receiver guard, and the exact request. Successful
routing passes the identical graph bytes and root to the existing compact
interpreter with fuel root + 1.

Not proved here. This module does not bound seed-proof validation by a
polynomial in wire size. Persistent updates, search, allocation and peak
storage are separate obligations.
-/
import TreeCalculus.GatDagPushValidate

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gdpSeedF (Ax G : Tree) : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 10 (.fork (Tree.quoteFO Ax) (.fork .leaf (.var 0)))) .leaf (.case (.var 0) .leaf .leaf (.call 0 (.fork (.var 1) (.fork (.stem .leaf) (.fork (.fork (.stem (.fork .leaf (Tree.quoteFO G))) (.var 6)) (.fork (.var 4) (.stem .leaf))))))) .leaf)))

def gdpLessF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.case (.var 2) (.stem .leaf) (.call 22 (.fork (.var 0) (.var 1))) .leaf) .leaf))

def gdpBoolF : Tree.FO :=
  (.case (.var 0) (.stem .leaf) (.case (.var 0) (.stem .leaf) .leaf .leaf) .leaf)

def gdpNodeF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 21 (.fork (.var 3) (.fork (.var 1) (.var 0)))))) (.case (.var 0) (.call 22 (.fork (.var 1) (.var 4))) (.case (.var 0) (.case (.var 2) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 22 (.fork (.var 3) (.var 9))) .leaf (.case (.call 22 (.fork (.var 2) (.var 10))) .leaf (.call 23 (.var 2)) .leaf) .leaf))) .leaf .leaf) .leaf) .leaf)))

def gdpListF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) (.stem .leaf) .leaf (.case (.call 24 (.fork (.var 3) (.var 1))) .leaf (.call 25 (.fork (.stem (.var 4)) (.var 1))) .leaf)))

def gdpNthF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 2) (.stem (.var 1)) (.call 26 (.fork (.var 1) (.var 0))) .leaf)))

def gdpInputF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 0 (.fork (.var 1) (.var 6))))) (.case (.var 0) (.call 0 (.fork (.var 1) (.var 3))) (.case (.var 0) (.case (.var 2) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 0 (.fork (.var 0) (.var 8))))) .leaf .leaf) .leaf) .leaf)))

def gdpRootF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 26 (.fork (.var 3) (.var 1))) .leaf (.call 27 (.fork (.var 0) (.var 1))) .leaf)))

def gdpCheckF (G : Tree) : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 4) .leaf .leaf (.case (.call 0 (.fork (.var 5) (Tree.quoteFO G))) .leaf (.case (.call 0 (.fork (.var 4) (.var 2))) .leaf (.case (.call 25 (.fork .leaf (.var 4))) .leaf (.call 28 (.fork (.var 5) (.fork (.var 6) (.var 3)))) .leaf) .leaf) .leaf)))))

def gdpRouteF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 4) .leaf .leaf (.case (.call 29 (.var 8)) .leaf (.stem (.fork (.stem (.var 4)) (.fork (.var 3) (.var 4)))) .leaf)))))

def gdpProgram (Ax G : Tree) : List Tree.FO := gpwProg ++
  [gdpSeedF Ax G, gdpLessF, gdpBoolF, gdpNodeF, gdpListF,
    gdpNthF, gdpInputF, gdpRootF, gdpCheckF G, gdpRouteF]

theorem gdpOld_agree (Ax G : Tree) {f : Nat} {body : Tree.FO}
    (h : gpwProg[f]? = some body) : (gdpProgram Ax G)[f]? = some body := by
  unfold gdpProgram
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem gdpOld (Ax G : Tree) {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gpwProg env e r) : Tree.Run (gdpProgram Ax G) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (gdpOld_agree Ax G hf) ib

theorem gdpAnd_run {P : List Tree.FO} {env : List Tree} {e f : Tree.FO}
    {b c : Bool} (he : Tree.Run P env e (gtBool b))
    (hf : b = true → Tree.Run P (.leaf :: env) f (gtBool c)) :
    Tree.Run P env (.case e .leaf f .leaf) (gtBool (b && c)) := by
  cases b with
  | false => exact .caseLeaf he .leaf
  | true => exact .caseStem he (hf rfl)

theorem gdpSeed_run (Ax G B x p : Tree) :
    Tree.Run (gdpProgram Ax G) [.fork B (.fork x p)] (gdpSeedF Ax G)
      (gtBool (gdpSeedB Ax G B x p)) := by
  have hc := gdpOld Ax G (gpwChkT_run Ax .leaf p)
  rcases gpwChkT_shape Ax .leaf p with h | ⟨s, c, h⟩
  · rw [h] at hc
    simp only [gdpSeedB, h]
    unfold gdpSeedF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call hc
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  · rw [h] at hc
    have he := gdpOld Ax G (gpwEq_run s (gtiSafe G B x))
    simp only [gdpSeedB, h]
    unfold gdpSeedF gtiSafe gpwEv gfbComp at *
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call hc
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem gdpLess_run (Ax G i k : Tree) :
    Tree.Run (gdpProgram Ax G) [.fork i k] gdpLessF (gtBool (gdpLess i k)) := by
  induction i generalizing k with
  | leaf => cases k <;> unfold gdpLess gdpLessF <;> repeat gpw_nav
  | fork a b ia ib => cases k <;> unfold gdpLess gdpLessF <;> repeat gpw_nav
  | stem i ih =>
    cases k with
    | leaf => unfold gdpLess gdpLessF; repeat gpw_nav
    | fork a b => unfold gdpLess gdpLessF; repeat gpw_nav
    | stem k =>
      have hr := ih k
      unfold gdpLess gdpLessF
      repeat gpw_nav

theorem gdpBool_run (Ax G t : Tree) :
    Tree.Run (gdpProgram Ax G) [t] gdpBoolF (gtBool (gdpBoolB t)) := by
  cases t with
  | leaf => unfold gdpBoolB gdpBoolF; repeat gpw_nav
  | fork a b => unfold gdpBoolB gdpBoolF; repeat gpw_nav
  | stem t => cases t <;> unfold gdpBoolB gdpBoolF <;> repeat gpw_nav

theorem gdpNode_run (Ax G k t : Tree) :
    Tree.Run (gdpProgram Ax G) [.fork k t] gdpNodeF (gtBool (gdpNodeB Ax G k t)) := by
  rcases t with _ | _ | ⟨tag, payload⟩
  · unfold gdpNodeB gdpNodeF; repeat gpw_nav
  · unfold gdpNodeB gdpNodeF; repeat gpw_nav
  · rcases tag with _ | tag | ⟨a, b⟩
    · rcases payload with _ | _ | ⟨B, payload⟩
      · unfold gdpNodeB gdpNodeF; repeat gpw_nav
      · unfold gdpNodeB gdpNodeF; repeat gpw_nav
      · rcases payload with _ | _ | ⟨x, p⟩
        · unfold gdpNodeB gdpNodeF; repeat gpw_nav
        · unfold gdpNodeB gdpNodeF; repeat gpw_nav
        · have hs := gdpSeed_run Ax G B x p
          unfold gdpNodeB gdpNodeF
          repeat gpw_nav
    · rcases tag with _ | tag | ⟨a, b⟩
      · have hi := gdpLess_run Ax G payload k
        unfold gdpNodeB gdpNodeF
        repeat gpw_nav
      · rcases tag with _ | tag | ⟨a, b⟩
        · rcases payload with _ | _ | ⟨i, payload⟩
          · unfold gdpNodeB gdpNodeF; repeat gpw_nav
          · unfold gdpNodeB gdpNodeF; repeat gpw_nav
          · rcases payload with _ | _ | ⟨j, b⟩
            · unfold gdpNodeB gdpNodeF; repeat gpw_nav
            · unfold gdpNodeB gdpNodeF; repeat gpw_nav
            · have hi := gdpLess_run Ax G i k
              have hj := gdpLess_run Ax G j k
              have hb := gdpBool_run Ax G b
              unfold gdpNodeB gdpNodeF
              repeat gpw_nav
              apply gdpAnd_run
              · apply Tree.Run.call ?_ rfl hi
                repeat gpw_nav
              · intro _
                apply gdpAnd_run
                · apply Tree.Run.call ?_ rfl hj
                  repeat gpw_nav
                · intro _
                  apply Tree.Run.call ?_ rfl hb
                  repeat gpw_nav
        · unfold gdpNodeB gdpNodeF; repeat gpw_nav
        · unfold gdpNodeB gdpNodeF; repeat gpw_nav
      · unfold gdpNodeB gdpNodeF; repeat gpw_nav
    · unfold gdpNodeB gdpNodeF; repeat gpw_nav

theorem gdpList_run (Ax G k t : Tree) :
    Tree.Run (gdpProgram Ax G) [.fork k t] gdpListF (gtBool (gdpListB Ax G k t)) := by
  induction t generalizing k with
  | leaf => unfold gdpListB gdpListF; repeat gpw_nav
  | stem t ih => unfold gdpListB gdpListF; repeat gpw_nav
  | fork n rest ihn ihrest =>
    have hn := gdpNode_run Ax G k n
    have hr := ihrest (.stem k)
    unfold gdpListB gdpListF
    repeat gpw_nav
    apply gdpAnd_run
    · apply Tree.Run.call ?_ rfl hn
      repeat gpw_nav
    · intro _
      apply Tree.Run.call ?_ rfl hr
      repeat gpw_nav

theorem gdpNth_run (Ax G code root : Tree) :
    Tree.Run (gdpProgram Ax G) [.fork code root] gdpNthF (gtOpt id (gdpNth code root)) := by
  induction code generalizing root with
  | leaf => unfold gdpNth gdpNthF gtOpt; repeat gpw_nav
  | stem t ih => unfold gdpNth gdpNthF gtOpt; repeat gpw_nav
  | fork n rest ihn ihrest =>
    cases root with
    | leaf => unfold gdpNth gdpNthF gtOpt; repeat gpw_nav
    | fork a b => unfold gdpNth gdpNthF gtOpt; repeat gpw_nav
    | stem i =>
      have hr := ihrest i
      unfold gdpNth gdpNthF
      repeat gpw_nav

theorem gdpInput_run (Ax G node x : Tree) :
    Tree.Run (gdpProgram Ax G) [.fork node x] gdpInputF (gtBool (gdpInputB node x)) := by
  rcases node with _ | _ | ⟨tag, payload⟩
  · unfold gdpInputB gdpInputF; repeat gpw_nav
  · unfold gdpInputB gdpInputF; repeat gpw_nav
  · rcases tag with _ | tag | ⟨a, b⟩
    · rcases payload with _ | _ | ⟨B, payload⟩
      · unfold gdpInputB gdpInputF; repeat gpw_nav
      · unfold gdpInputB gdpInputF; repeat gpw_nav
      · rcases payload with _ | _ | ⟨y, p⟩
        · unfold gdpInputB gdpInputF; repeat gpw_nav
        · unfold gdpInputB gdpInputF; repeat gpw_nav
        · have he := gdpOld Ax G (gpwEq_run y x)
          unfold gdpInputB gdpInputF
          repeat gpw_nav
    · rcases tag with _ | tag | ⟨a, b⟩
      · have he := gdpOld Ax G (gpwEq_run payload x)
        unfold gdpInputB gdpInputF
        repeat gpw_nav
      · rcases tag with _ | tag | ⟨a, b⟩
        · rcases payload with _ | _ | ⟨i, payload⟩
          · unfold gdpInputB gdpInputF; repeat gpw_nav
          · unfold gdpInputB gdpInputF; repeat gpw_nav
          · rcases payload with _ | _ | ⟨j, b⟩
            · unfold gdpInputB gdpInputF; repeat gpw_nav
            · unfold gdpInputB gdpInputF; repeat gpw_nav
            · have he := gdpOld Ax G (gpwEq_run b x)
              unfold gdpInputB gdpInputF
              repeat gpw_nav
        · unfold gdpInputB gdpInputF; repeat gpw_nav
        · unfold gdpInputB gdpInputF; repeat gpw_nav
      · unfold gdpInputB gdpInputF; repeat gpw_nav
    · unfold gdpInputB gdpInputF; repeat gpw_nav

theorem gdpRoot_run (Ax G code root x : Tree) :
    Tree.Run (gdpProgram Ax G) [.fork code (.fork root x)] gdpRootF
      (gtBool (gdpRootB code root x)) := by
  have hn := gdpNth_run Ax G code root
  cases hc : gdpNth code root with
  | none =>
    rw [hc] at hn
    simp only [gtOpt] at hn
    simp only [gdpRootB, hc]
    unfold gdpRootF
    repeat gpw_nav
    gpw_call hn
    repeat gpw_nav
  | some node =>
    rw [hc] at hn
    simp only [gtOpt, id_eq] at hn
    have hi := gdpInput_run Ax G node x
    simp only [gdpRootB, hc]
    unfold gdpRootF
    repeat gpw_nav
    gpw_call hn
    repeat gpw_nav

theorem gdpCheck_framed (Ax G H certified code requested x : Tree) :
    Tree.Run (gdpProgram Ax G)
      [.fork (.fork H (.fork certified code)) (.fork requested x)] (gdpCheckF G)
      (gtBool (gdpCheckB Ax G
        (.fork (.fork H (.fork certified code)) (.fork requested x)))) := by
  have hg := gdpOld Ax G (gpwEq_run H G)
  have he := gdpOld Ax G (gpwEq_run certified requested)
  have hl := gdpList_run Ax G .leaf code
  have hr := gdpRoot_run Ax G code certified x
  unfold gdpCheckB gdpCheckF
  repeat gpw_nav
  apply gdpAnd_run
  · apply Tree.Run.call ?_ rfl hg
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  · intro _
    apply gdpAnd_run
    · apply Tree.Run.call ?_ rfl he
      repeat gpw_nav
    · intro _
      apply gdpAnd_run
      · apply Tree.Run.call ?_ rfl hl
        repeat gpw_nav
      · intro _
        apply Tree.Run.call ?_ rfl hr
        repeat gpw_nav

/-- Total first-order execution on every raw tree, including malformed framing. -/
theorem gdpCheck_run (Ax G raw : Tree) :
    Tree.Run (gdpProgram Ax G) [raw] (gdpCheckF G) (gtBool (gdpCheckB Ax G raw)) := by
  rcases raw with _ | _ | ⟨_ | _ | ⟨H, _ | _ | ⟨root, code⟩⟩,
    _ | _ | ⟨requested, x⟩⟩
  all_goals first
    | exact gdpCheck_framed _ _ _ _ _ _ _
    | (unfold gdpCheckB gdpCheckF; repeat gpw_nav)

theorem gdpRoute_framed (Ax G H certified code requested x : Tree) :
    Tree.Run (gdpProgram Ax G)
      [.fork (.fork H (.fork certified code)) (.fork requested x)] gdpRouteF
      (gdpRoute Ax G (.fork (.fork H (.fork certified code)) (.fork requested x))) := by
  have hc := gdpCheck_run Ax G
    (.fork (.fork H (.fork certified code)) (.fork requested x))
  cases hb : gdpCheckB Ax G
      (.fork (.fork H (.fork certified code)) (.fork requested x)) with
  | false =>
    rw [hb] at hc
    simp only [gdpRoute, hb, Bool.false_eq_true, ite_false]
    unfold gdpRouteF
    repeat gpw_nav
    gpw_call hc
    repeat gpw_nav
  | true =>
    rw [hb] at hc
    simp only [gdpRoute, hb, ite_true]
    unfold gdpRouteF
    repeat gpw_nav
    gpw_call hc
    repeat gpw_nav

theorem gdpRoute_run (Ax G raw : Tree) :
    Tree.Run (gdpProgram Ax G) [raw] gdpRouteF (gdpRoute Ax G raw) := by
  rcases raw with _ | _ | ⟨_ | _ | ⟨H, _ | _ | ⟨root, code⟩⟩,
    _ | _ | ⟨requested, x⟩⟩
  all_goals first
    | exact gdpRoute_framed _ _ _ _ _ _ _
    | (unfold gdpRoute gdpRouteF; repeat gpw_nav)

def gdpCheckT (Ax G : Tree) : Tree := Tree.fxEntry (gdpProgram Ax G) 29

def gdpRouteT (Ax G : Tree) : Tree := Tree.fxEntry (gdpProgram Ax G) 30

theorem gdpCheck_evalC (Ax G raw : Tree) :
    ∃ validationSteps, Tree.EvalC (gdpCheckT Ax G) raw
      (gtBool (gdpCheckB Ax G raw)) validationSteps := by
  obtain ⟨k, weight, hc⟩ := Tree.gcRunC_of_run (gdpCheck_run Ax G raw)
  exact ⟨_, gcEntry_sim (show (gdpProgram Ax G)[29]? = some (gdpCheckF G) from rfl) hc⟩

theorem gdpCheck_eval (Ax G raw : Tree) :
    Tree.Eval (gdpCheckT Ax G) raw (gtBool (gdpCheckB Ax G raw)) :=
  (gdpCheck_evalC Ax G raw).choose_spec.eval

theorem gdpCheck_all_spec (Ax G raw result : Tree) :
    Tree.Eval (gdpCheckT Ax G) raw result ↔ result = gtBool (gdpCheckB Ax G raw) := by
  constructor
  · intro h; exact Tree.Eval.det h (gdpCheck_eval Ax G raw)
  · rintro rfl; exact gdpCheck_eval Ax G raw

/-- The actual total compiled validator accepts iff the independent relation. -/
theorem gdpCheck_accept_iff (P : GtiSch) (G raw : Tree) :
    Tree.Eval (gdpCheckT P.Ax G) raw Tree.tt ↔ gdpAccepted P G raw := by
  rw [gdpCheck_all_spec, ← gdpCheckB_iff P G raw]
  cases gdpCheckB P.Ax G raw <;> simp [gtBool, Tree.tt]

theorem gdpRoute_evalC (Ax G raw : Tree) :
    ∃ validationSteps, Tree.EvalC (gdpRouteT Ax G) raw
      (gdpRoute Ax G raw) validationSteps := by
  obtain ⟨k, weight, hc⟩ := Tree.gcRunC_of_run (gdpRoute_run Ax G raw)
  exact ⟨_, gcEntry_sim (show (gdpProgram Ax G)[30]? = some gdpRouteF from rfl) hc⟩

theorem gdpRoute_eval (Ax G raw : Tree) :
    Tree.Eval (gdpRouteT Ax G) raw (gdpRoute Ax G raw) :=
  (gdpRoute_evalC Ax G raw).choose_spec.eval

theorem gdpRoute_all_spec (Ax G raw result : Tree) :
    Tree.Eval (gdpRouteT Ax G) raw result ↔ result = gdpRoute Ax G raw := by
  constructor
  · intro h; exact Tree.Eval.det h (gdpRoute_eval Ax G raw)
  · rintro rfl; exact gdpRoute_eval Ax G raw

end Gat
end TreeCalculus

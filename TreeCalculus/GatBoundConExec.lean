/-
# The literal frozen-S₁ extension as compiled tree programs

The original `gpwBx` continues to mean S₁ provability. This module compiles
`gbsChk`, including its reserved-tag dispatch and malformed inputs, using a
program table whose first twenty-one functions are literally `gpwProg`.
The input schemes are explicit data, not a reinterpretation of old boxes.

**`gbe14ChkT_rel`** relates every checker answer to `gbsChk` through `gpwRelO`.
**`gbe14SearchT_tt`**, **`gbe14SearchT_ff`** and **`gbe14SearchT_total`** give
exact bounded search and boolean totality. Grade is checked certificate size;
the binary cost encoding, stored data size and execution time are distinct.

The stronger-system/old-reflection construction is standard (Cook 1975
[Rec, round12-lit §K]); no novelty claim or Pudlák arithmetic interpretation
is made. Only the local literature survey was inspected for these attributions.

Not proved here. No runtime bound or own-modality rules are asserted here.
The evaluation-shaped frozen-search box is distinct from both old `gpwBx`
and any later system extended with its own reflection rules.
-/
import TreeCalculus.GatBoundConFullSearch
import TreeCalculus.GatPrudentBot

namespace TreeCalculus
namespace Gat

def gbe14ChkF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 2) (.call 10 (.fork (.var 0) (.fork .leaf (.var 2)))) (.call 10 (.fork (.var 1) (.fork .leaf (.var 3)))) (.case (.call 0 (.fork (.var 1) (.fork .leaf .leaf))) (.case (.call 0 (.fork (.var 1) (.fork .leaf (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))) (.call 10 (.fork (.var 2) (.fork .leaf (.var 4)))) (.call 10 (.fork (.var 4) (.fork .leaf (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) (.var 1))))) .leaf) (.case (.var 1) .leaf .leaf (.call 22 (.fork (.var 5) (.fork (.call 21 (.fork (.var 8) (.var 1))) (.call 21 (.fork (.var 8) (.var 0))))))) .leaf))))

def gbe14MPF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf (.case (.var 0) .leaf .leaf (.case (.var 3) .leaf (.case (.var 0) .leaf .leaf (.call 10 (.fork (.var 9) (.fork (.fork (.fork (.var 3) (.var 4)) (.fork (.fork (.var 0) (.var 1)) .leaf)) (.fork (.stem (.stem .leaf)) (.fork (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) .leaf) (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) (.stem .leaf)))))))) .leaf)) .leaf)))

def gbe14AccF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 21 (.fork (.var 5) (.var 1))) .leaf (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 1) (.var 3))) .leaf (.call 5 (.fork (.var 1) (.var 7))) .leaf)) .leaf))))

def gbe14AnyF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 23 (.fork (.var 7) (.fork (.var 5) (.fork (.var 1) (.var 3))))) (.call 24 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0))))) (.stem .leaf) .leaf)))))

def gbe14SearchF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 24 (.fork (.var 3) (.fork (.var 1) (.fork (.var 0) (.call 18 (.var 1))))))))

/-- The old function table is a literal prefix. -/
def gbe14Prog : List Tree.FO := gpwProg ++
  [gbe14ChkF, gbe14MPF, gbe14AccF, gbe14AnyF, gbe14SearchF]

theorem gbe14Prog_agree {f : Nat} {b : Tree.FO} (h : gpwProg[f]? = some b) :
    gbe14Prog[f]? = some b := by
  have hf : f < gpwProg.length := lt_of_getElem?_some h
  simpa only [gbe14Prog, List.getElem?_append_left hf] using h

/-- Every old run is preserved, with exactly the same result. -/
theorem gbe14OldRun {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gpwProg env e r) : Tree.Run gbe14Prog env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih1 ih2 => exact .caseLeaf ih1 ih2
  | caseStem _ _ ih1 ih2 => exact .caseStem ih1 ih2
  | caseFork _ _ ih1 ih2 => exact .caseFork ih1 ih2
  | call _ h _ ih1 ih2 => exact .call ih1 (gbe14Prog_agree h) ih2

theorem gbe14Prog_wf : Tree.WFP gbe14Prog := by
  intro f b h
  have hall : gbe14Prog.all (fun b => gtWfeB gbe14Prog.length b 1) = true := by
    decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall b (List.mem_of_getElem? h))

/-- The schemes supplied to the frozen checker. -/
def gbe14Data : Tree := .fork gbsAx gpbAx

/-- MP reuses the old checker with two explicitly supplied hypothesis entries. -/
def gbe14MP (A r1 r2 : Tree) : Tree :=
  match r1, r2 with
  | .stem (.fork s1 c1), .stem (.fork s2 c2) =>
    gpwChkT A (.fork (.fork c1 s1) (.fork (.fork c2 s2) .leaf))
      (gpwPMP (gpwPHyp .leaf) (gpwPHyp (.stem .leaf)))
  | _, _ => .leaf

/-- The literal new dispatch, preserving the original fallback. -/
def gbe14ChkT : Tree → Tree
  | .fork tag pl =>
    if tag = .fork .leaf .leaf then
      match pl with
      | .fork p q => gbe14MP gpbAx (gbe14ChkT p) (gbe14ChkT q)
      | _ => .leaf
    else if tag = .fork .leaf (Tree.num 6) then
      gpwChkT gbsAx .leaf (.fork (Tree.num 8) pl)
    else gpwChkT gpbAx .leaf (.fork tag pl)
  | t => gpwChkT gpbAx .leaf t

theorem gbe14MP_rel {o1 o2 : Option (Tree × Nat)} {r1 r2 : Tree}
    (h1 : gpwRelO o1 r1) (h2 : gpwRelO o2 r2) :
    gpwRelO (gpwMPC o1 o2) (gbe14MP gpbAx r1 r2) := by
  cases o1 with
  | none => have e : r1 = .leaf := h1; subst r1; exact rfl
  | some p =>
    obtain ⟨s1, c1⟩ := p
    obtain ⟨c1T, rfl, v1⟩ := h1
    cases o2 with
    | none =>
      have e : r2 = .leaf := h2
      subst r2
      rcases s1 with _ | _ | ⟨_ | _ | ⟨_,_⟩, _ | _ | ⟨_,_⟩⟩ <;> rfl
    | some p =>
      obtain ⟨s2, c2⟩ := p
      obtain ⟨c2T, rfl, v2⟩ := h2
      have h := gpwChkT_rel gpbAx
        (.fork (.fork c1T s1) (.fork (.fork c2T s2) .leaf))
        (gpwPMP (gpwPHyp .leaf) (gpwPHyp (.stem .leaf)))
      simpa only [gbe14MP, gpwChk, gpwPMP, gpwPHyp, gpwHypC,
        gpwNth, gpwFuel, gpwEntS, gpwEntK, v1, v2] using h

/-- **Every tree, including malformed reserved payloads, has the exact checker answer.** -/
theorem gbe14ChkT_rel (t : Tree) : gpwRelO (gbsChk t) (gbe14ChkT t) := by
  cases t with
  | leaf => exact gpwChkT_rel gpbAx .leaf .leaf
  | stem t => exact gpwChkT_rel gpbAx .leaf (.stem t)
  | fork tag pl =>
    by_cases hm : tag = .fork .leaf .leaf
    · subst tag
      cases pl with
      | leaf => rfl
      | stem p => rfl
      | fork p q =>
        simpa only [gbsChk, gbe14ChkT, ite_true] using
          gbe14MP_rel (gbe14ChkT_rel p) (gbe14ChkT_rel q)
    · by_cases ha : tag = .fork .leaf (Tree.num 6)
      · subst tag
        have h := gpwChkT_rel gbsAx .leaf (.fork (Tree.num 8) pl)
        unfold gbsChk gbe14ChkT
        simpa [gpwChk, Tree.num] using h
      · unfold gbsChk gbe14ChkT
        simpa only [hm, ha, ite_false] using gpwChkT_rel gpbAx .leaf (.fork tag pl)
termination_by t.size
decreasing_by all_goals simp_all only [Tree.size] <;> omega

theorem gbe14ChkT_shape (t : Tree) :
    gbe14ChkT t = .leaf ∨ ∃ s c, gbe14ChkT t = .stem (.fork s c) := by
  have h := gbe14ChkT_rel t
  cases hc : gbsChk t with
  | none => exact Or.inl (by simpa only [hc, gpwRelO] using h)
  | some p =>
    obtain ⟨s, c⟩ := p
    rw [hc] at h
    obtain ⟨cT, he, _⟩ := h
    exact Or.inr ⟨s, cT, he⟩

theorem gbe14MP_run (A : Tree) (r1 r2 : Tree) :
    Tree.Run gbe14Prog [.fork A (.fork r1 r2)] gbe14MPF (gbe14MP A r1 r2) := by
  cases r1 with
  | leaf => unfold gbe14MP gbe14MPF; repeat gpw_nav
  | fork a b => unfold gbe14MP gbe14MPF; repeat gpw_nav
  | stem u =>
    cases u with
    | leaf => unfold gbe14MP gbe14MPF; repeat gpw_nav
    | stem u => unfold gbe14MP gbe14MPF; repeat gpw_nav
    | fork s1 c1 =>
      cases r2 with
      | leaf => unfold gbe14MP gbe14MPF; repeat gpw_nav
      | fork a b => unfold gbe14MP gbe14MPF; repeat gpw_nav
      | stem v =>
        cases v with
        | leaf => unfold gbe14MP gbe14MPF; repeat gpw_nav
        | stem v => unfold gbe14MP gbe14MPF; repeat gpw_nav
        | fork s2 c2 =>
          have h := gbe14OldRun (gpwChkT_run A
            (.fork (.fork c1 s1) (.fork (.fork c2 s2) .leaf))
            (gpwPMP (gpwPHyp .leaf) (gpwPHyp (.stem .leaf))))
          unfold gbe14MP gbe14MPF
          repeat gpw_nav

theorem gbe14ChkT_run (t : Tree) :
    Tree.Run gbe14Prog [.fork gbe14Data t] gbe14ChkF (gbe14ChkT t) := by
  have old := gbe14OldRun (gpwChkT_run gpbAx .leaf t)
  cases t with
  | leaf => unfold gbe14ChkF gbe14Data; repeat gpw_nav
  | stem t => unfold gbe14ChkF gbe14Data; repeat gpw_nav
  | fork tag pl =>
    have ie1 := gbe14OldRun (gpwEq_run tag (.fork .leaf .leaf))
    have ie2 := gbe14OldRun (gpwEq_run tag (.fork .leaf (Tree.num 6)))
    by_cases hm : tag = .fork .leaf .leaf
    · subst tag
      rw [decide_eq_true (rfl : Tree.fork Tree.leaf Tree.leaf = .fork .leaf .leaf)] at ie1
      unfold gbe14ChkT
      simp only [ite_true]
      cases pl with
      | leaf =>
        change Tree.Run gbe14Prog _ gbe14ChkF .leaf
        unfold gbe14ChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
      | stem p =>
        change Tree.Run gbe14Prog _ gbe14ChkF .leaf
        unfold gbe14ChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
      | fork p q =>
        have ip := gbe14ChkT_run p
        have iq := gbe14ChkT_run q
        have im := gbe14MP_run gpbAx (gbe14ChkT p) (gbe14ChkT q)
        unfold gbe14ChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
    · rw [decide_eq_false hm] at ie1
      by_cases ha : tag = .fork .leaf (Tree.num 6)
      · subst tag
        rw [decide_eq_true (rfl : Tree.fork Tree.leaf (Tree.num 6) = .fork .leaf (Tree.num 6))] at ie2
        have ia := gbe14OldRun (gpwChkT_run gbsAx .leaf (.fork (Tree.num 8) pl))
        unfold gbe14ChkT
        simp only [hm, ite_false, ite_true]
        unfold gbe14ChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
        gpw_call ie2
        repeat gpw_nav
      · rw [decide_eq_false ha] at ie2
        unfold gbe14ChkT
        simp only [hm, ha, ite_false]
        unfold gbe14ChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
        gpw_call ie2
        repeat gpw_nav
termination_by t.size
decreasing_by all_goals simp_all only [Tree.size] <;> omega

/-- The checker entry returns its literal optional sentence/cost encoding. -/
def gbe14ChkTree : Tree := Tree.fxEntry gbe14Prog 21

theorem gbe14ChkTree_spec (t r : Tree) :
    Tree.Eval gbe14ChkTree (.fork gbe14Data t) r ↔ r = gbe14ChkT t := by
  have hs := (Tree.fxCompile_exact gbe14Prog gbe14Prog_wf
    (f := 21) (body := gbe14ChkF) rfl).2
  constructor
  · intro h; exact Tree.Run.det (hs _ _ |>.2 h) (gbe14ChkT_run t)
  · intro h; subst r; exact (hs _ _).1 (gbe14ChkT_run t)

/-- Old certificates remain literally unchanged, including exact checked costs. -/
theorem gbe14Include_checked {t s : Tree} {c : Nat}
    (h : GpwChkR gpbAx .leaf t s c) :
    gbsChk t = some (s,c) ∧ ∃ cT,
      Tree.Eval gbe14ChkTree (.fork gbe14Data t) (.stem (.fork s cT)) ∧ gpwVal cT = c := by
  have hc := gbsInclude_checked h
  have hr := gbe14ChkT_rel t
  rw [hc] at hr
  obtain ⟨cT, he, hv⟩ := hr
  exact ⟨hc, cT, (gbe14ChkTree_spec _ _).2 he.symm, hv⟩

/-- Acceptance uses binary comparison but exactly the extension's checked cost. -/
def gbe14AccB (kN t s : Tree) : Bool :=
  match gbe14ChkT t with
  | .stem (.fork s1 c) => decide (s1 = s) && (gpwLL c kN).1
  | _ => false

theorem gbe14Acc_run (kN t s : Tree) :
    Tree.Run gbe14Prog [.fork gbe14Data (.fork kN (.fork t s))] gbe14AccF
      (gtBool (gbe14AccB kN t s)) := by
  have ic := gbe14ChkT_run t
  rcases gbe14ChkT_shape t with h | ⟨s1,c,h⟩
  · rw [h] at ic
    simp only [gbe14AccB, h]
    unfold gbe14AccF
    repeat gpw_nav
    gpw_call ic
    repeat gpw_nav
  · rw [h] at ic
    have ie := gbe14OldRun (gpwEq_run s1 s)
    have il := gbe14OldRun (gpwLL_run c kN).1
    by_cases hs : s1 = s
    · rw [decide_eq_true hs] at ie
      simp only [gbe14AccB, h, decide_eq_true hs, Bool.true_and]
      unfold gbe14AccF
      repeat gpw_nav
      gpw_call ic
      repeat gpw_nav
      gpw_call ie
      repeat gpw_nav
    · rw [decide_eq_false hs] at ie
      simp only [gbe14AccB, h, decide_eq_false hs, Bool.false_and]
      unfold gbe14AccF
      repeat gpw_nav
      gpw_call ic
      repeat gpw_nav
      gpw_call ie
      repeat gpw_nav

theorem gbe14Acc_eq (kN t s : Tree) : gbe14AccB kN t s = gbsAccept (gpwVal kN) s t := by
  have hr := gbe14ChkT_rel t
  cases hc : gbsChk t with
  | none =>
    rw [hc] at hr
    have e : gbe14ChkT t = .leaf := hr
    simp [gbe14AccB, gbsAccept, hc, e]
  | some p =>
    obtain ⟨s1,c⟩ := p
    rw [hc] at hr
    obtain ⟨cT,e,v⟩ := hr
    simp only [gbe14AccB, gbsAccept, hc, e, gpwLL_eq, v]

theorem gbe14Any_run (kN s : Tree) : ∀ l : List Tree,
    Tree.Run gbe14Prog [.fork gbe14Data (.fork kN (.fork s (Tree.encEnv l)))]
      gbe14AnyF (gtBool (l.any (fun t => gbe14AccB kN t s)))
  | [] => by unfold gbe14AnyF; repeat gpw_nav
  | t :: r => by
    have ia := gbe14Acc_run kN t s
    have ih := gbe14Any_run kN s r
    cases hb : gbe14AccB kN t s
    · rw [hb] at ia
      simp only [List.any_cons, hb, Bool.false_or]
      unfold gbe14AnyF
      repeat gpw_nav
      gpw_call ia
      repeat gpw_nav
    · rw [hb] at ia
      simp only [List.any_cons, hb, Bool.true_or]
      unfold gbe14AnyF
      repeat gpw_nav
      gpw_call ia
      repeat gpw_nav

theorem gbe14Search_run (kN s : Tree) :
    Tree.Run gbe14Prog [.fork gbe14Data (.fork kN s)] gbe14SearchF
      (gtBool (gbsSearch (gpwVal kN) s)) := by
  have iall := gbe14OldRun (gpwAll_run (gpwVal kN) kN rfl)
  have iany := gbe14Any_run kN s (gpwAll (gpwVal kN))
  simp only [gbe14Acc_eq] at iany
  unfold gbe14SearchF
  repeat gpw_nav

/-- The compiled first-order search entry. -/
def gbe14SearchCoreT : Tree := Tree.fxEntry gbe14Prog 25

theorem gbe14SearchCore_eval (kN s : Tree) :
    Tree.Eval gbe14SearchCoreT (.fork gbe14Data (.fork kN s))
      (gtBool (gbsSearch (gpwVal kN) s)) :=
  ((Tree.fxCompile_exact gbe14Prog gbe14Prog_wf
    (f := 25) (body := gbe14SearchF) rfl).2 _ _).1 (gbe14Search_run kN s)

/-- Normalize the scheme-data field, retaining the entire query payload. -/
def gbe14QueryBody : Tree.Expr (Option Empty) :=
  gpvMkF (.const gbe14Data) (gfbSndE (.var none))

def gbe14QueryT : Tree := Tree.Expr.lam gfbE0 gbe14QueryBody

theorem gbe14Query_run (q : Tree) :
    Tree.Eval gbe14QueryT q (.fork gbe14Data (gfbSnd q)) := by
  apply Tree.Expr.lam_spec
  exact (gpvMkF_ev (Tree.Expr.EvC.const gbe14Data)
    (gfbSndE_ev (Tree.Expr.EvC.var none))).ev

/-- The actual total compiled search; the scheme field is frozen by code. -/
def gbe14SearchT : Tree := gfbComp gbe14SearchCoreT gbe14QueryT

theorem gbe14SearchT_eval (kN s : Tree) :
    Tree.Eval gbe14SearchT (.fork gbe14Data (.fork kN s))
      (gtBool (gbsSearch (gpwVal kN) s)) :=
  gfbComp_eval (gbe14Query_run _) (gbe14SearchCore_eval kN s)

/-- Output on every input, including malformed outer queries. -/
def gbe14SearchOut : Tree → Tree
  | .fork _ (.fork kN s) => gtBool (gbsSearch (gpwVal kN) s)
  | _ => Tree.ff

theorem gbe14SearchT_all (q : Tree) : Tree.Eval gbe14SearchT q (gbe14SearchOut q) := by
  apply gfbComp_eval (gbe14Query_run q)
  cases q with
  | leaf =>
    apply ((Tree.fxCompile_exact gbe14Prog gbe14Prog_wf
      (f := 25) (body := gbe14SearchF) rfl).2 _ _).1
    unfold gbe14SearchF
    repeat gpw_nav
  | stem t =>
    apply ((Tree.fxCompile_exact gbe14Prog gbe14Prog_wf
      (f := 25) (body := gbe14SearchF) rfl).2 _ _).1
    unfold gbe14SearchF
    repeat gpw_nav
  | fork A payload =>
    cases payload with
    | leaf =>
      apply ((Tree.fxCompile_exact gbe14Prog gbe14Prog_wf
        (f := 25) (body := gbe14SearchF) rfl).2 _ _).1
      unfold gbe14SearchF
      repeat gpw_nav
    | stem t =>
      apply ((Tree.fxCompile_exact gbe14Prog gbe14Prog_wf
        (f := 25) (body := gbe14SearchF) rfl).2 _ _).1
      unfold gbe14SearchF
      repeat gpw_nav
    | fork kN s => exact gbe14SearchCore_eval kN s

/-- Every arbitrary input has a boolean answer, not only well-formed queries. -/
theorem gbe14SearchT_all_total (q : Tree) :
    Tree.Eval gbe14SearchT q Tree.tt ∨ Tree.Eval gbe14SearchT q Tree.ff := by
  have h := gbe14SearchT_all q
  cases q with
  | leaf => exact Or.inr h
  | stem _ => exact Or.inr h
  | fork A payload =>
    cases payload with
    | leaf => exact Or.inr h
    | stem _ => exact Or.inr h
    | fork kN s =>
      cases hb : gbsSearch (gpwVal kN) s
      · exact Or.inr (by simpa only [gbe14SearchOut, hb, gtBool, Tree.tt, Tree.ff] using h)
      · exact Or.inl (by simpa only [gbe14SearchOut, hb, gtBool, Tree.tt, Tree.ff] using h)

/-- **Compiled search cooperates exactly on extension proofs.** -/
theorem gbe14SearchT_tt {kN s : Tree} :
    Tree.Eval gbe14SearchT (.fork gbe14Data (.fork kN s)) Tree.tt ↔
      gbsPrv (gpwVal kN) s := by
  constructor
  · intro h
    have e := Tree.Eval.det h (gbe14SearchT_eval kN s)
    cases hb : gbsSearch (gpwVal kN) s with
    | false => rw [hb] at e; cases e
    | true => exact gbsSearch_iff.1 hb
  · intro h
    have he := gbe14SearchT_eval kN s
    rw [gbsSearch_iff.2 h] at he
    exact he

/-- **Compiled search defects exactly when there is no extension proof.** -/
theorem gbe14SearchT_ff {kN s : Tree} :
    Tree.Eval gbe14SearchT (.fork gbe14Data (.fork kN s)) Tree.ff ↔
      ¬ gbsPrv (gpwVal kN) s := by
  constructor
  · intro h hp
    have e := Tree.Eval.det h (gbe14SearchT_tt.2 hp)
    cases e
  · intro h
    have he := gbe14SearchT_eval kN s
    cases hb : gbsSearch (gpwVal kN) s with
    | false => rw [hb] at he; exact he
    | true => exact absurd (gbsSearch_iff.1 hb) h

/-- **Totality includes every malformed grade numeral and sentence tree.** -/
theorem gbe14SearchT_total (kN s : Tree) :
    Tree.Eval gbe14SearchT (.fork gbe14Data (.fork kN s)) Tree.tt ∨
      Tree.Eval gbe14SearchT (.fork gbe14Data (.fork kN s)) Tree.ff := by
  have h := gbe14SearchT_eval kN s
  cases hb : gbsSearch (gpwVal kN) s
  · exact Or.inr (by simpa only [hb, gtBool, Tree.tt, Tree.ff] using h)
  · exact Or.inl (by simpa only [hb, gtBool, Tree.tt, Tree.ff] using h)

theorem gbe14Search_tt (k : Nat) (s : Tree) :
    Tree.Eval gbe14SearchT (gfbQuery gbe14Data k s) Tree.tt ↔ gbsPrv k s := by
  simpa only [gfbQuery, gpwVal_N] using (gbe14SearchT_tt (kN := gpwN k) (s := s))

theorem gbe14Search_ff (k : Nat) (s : Tree) :
    Tree.Eval gbe14SearchT (gfbQuery gbe14Data k s) Tree.ff ↔ ¬ gbsPrv k s := by
  simpa only [gfbQuery, gpwVal_N] using (gbe14SearchT_ff (kN := gpwN k) (s := s))

end Gat
end TreeCalculus

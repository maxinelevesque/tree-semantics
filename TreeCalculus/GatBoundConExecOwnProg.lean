/-
# Compiled own-checker search with an explicit literal code fixed point

This module compiles the separate own checker and ties its search-code
parameter through `gfbSelf`, which reconstructs the actual closed search
from its own literal template. Own boxes remain ordinary evaluation
sentences under the unchanged old truth predicate.

**`gbe14OwnFixed`** proves the literal self-code passed to the checker is the
actual closed `gbe14OwnSearchT`. **`gbe14OwnSearch_tt`** and
**`gbe14OwnSearch_ff`** identify its answers with own bounded provability;
**`gbe14OwnSearch_total`** covers every input tree, including malformed ones.
**`gbe14OwnSound`** proves every own theorem true under unchanged
`gpwTrue gpbAx`. Grade is certificate size; no execution-time bound follows
from the checker/search adequacy theorem.

Not proved here. No polynomial runtime or complete sixteen-cell table is
asserted. The strict reflection-cost guard is checked by comparison, and
its soundness uses descent in certificate cost, not old-S₁ reflection.
-/
import TreeCalculus.GatBoundConExecOwn

namespace TreeCalculus
namespace Gat

def gbe14OwnChkF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 2) (.call 21 (.fork (.var 3) (.var 2))) (.call 21 (.fork (.var 4) (.var 3))) (.case (.call 0 (.fork (.var 1) (.fork .leaf .leaf))) (.case (.call 0 (.fork (.var 1) (.fork .leaf (.stem .leaf)))) (.case (.call 0 (.fork (.var 1) (.fork .leaf (.stem (.stem .leaf))))) (.case (.call 0 (.fork (.var 1) (.fork .leaf (.stem (.stem (.stem .leaf)))))) (.case (.call 0 (.fork (.var 1) (.fork .leaf (.stem (.stem (.stem (.stem .leaf))))))) (.case (.call 0 (.fork (.var 1) (.fork .leaf (.stem (.stem (.stem (.stem (.stem .leaf)))))))) (.call 21 (.fork (.var 5) (.var 4))) (.call 37 (.fork (.var 8) (.fork (.var 5) (.var 1)))) .leaf) (.call 36 (.fork (.var 8) (.fork (.var 5) (.var 1)))) .leaf) (.call 32 (.fork (.var 8) (.fork (.var 5) (.var 1)))) .leaf) (.call 28 (.fork (.var 8) (.fork (.var 5) (.var 1)))) .leaf) (.case (.var 1) .leaf .leaf (.call 27 (.fork (.var 10) (.fork (.var 7) (.fork (.var 1) (.call 26 (.fork (.var 10) (.fork (.var 8) (.var 0))))))))) .leaf) (.case (.var 1) .leaf .leaf (.call 22 (.fork (.var 5) (.fork (.call 26 (.fork (.var 10) (.fork (.var 8) (.var 1)))) (.call 26 (.fork (.var 10) (.fork (.var 8) (.var 0)))))))) .leaf)))))

def gbe14OwnNecF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.case (.var 0) .leaf .leaf (.case (.call 5 (.fork (.var 0) (.var 4))) .leaf (.stem (.fork (.fork (.stem .leaf) (.fork (.var 9) (.fork (.fork (.var 5) (.var 2)) (.stem .leaf)))) (.call 3 (.var 7)))) .leaf)) .leaf))))

def gbe14OwnReflF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 6 (.fork (.var 3) (.call 3 (.var 5)))) .leaf (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.var 8) (.fork (.fork (.var 4) (.var 2)) (.stem .leaf)))) (.var 2))) (.call 3 (.var 6)))) .leaf)))))

def gbe14OwnAccF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 26 (.fork (.var 7) (.fork (.var 5) (.var 1)))) .leaf (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 1) (.var 3))) .leaf (.call 5 (.fork (.var 1) (.var 7))) .leaf)) .leaf)))))

def gbe14OwnAnyF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 29 (.fork (.var 9) (.fork (.var 7) (.fork (.var 5) (.fork (.var 1) (.var 3)))))) (.call 30 (.fork (.var 9) (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0)))))) (.stem .leaf) .leaf))))))

def gbe14OwnSearchF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 30 (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.fork (.var 0) (.call 18 (.var 1))))))))))

def gbe14OwnLawF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.call 33 (.fork (.var 5) (.fork (.var 3) (.var 0)))) (.case (.var 0) (.call 34 (.fork (.var 6) (.fork (.var 4) (.var 1)))) (.case (.var 0) (.call 35 (.fork (.var 7) (.fork (.var 5) (.var 2)))) .leaf .leaf) .leaf) .leaf))))

def gbe14OwnMonoF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 5 (.fork (.var 3) (.var 1))) .leaf (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.var 8) (.fork (.fork (.var 4) (.var 1)) (.stem .leaf)))) (.fork (.stem .leaf) (.fork (.var 8) (.fork (.fork (.var 2) (.var 1)) (.stem .leaf)))))) (.call 3 (.var 6)))) .leaf)))))

def gbe14OwnDistF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 5 (.fork (.call 2 (.fork (.call 2 (.fork (.var 7) (.var 5))) (.stem (.fork .leaf (.stem .leaf))))) (.var 3))) .leaf (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.var 12) (.fork (.fork (.var 8) (.fork .leaf (.fork (.var 2) (.var 1)))) (.stem .leaf)))) (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.var 12) (.fork (.fork (.var 6) (.var 2)) (.stem .leaf)))) (.fork (.stem .leaf) (.fork (.var 12) (.fork (.fork (.var 4) (.var 1)) (.stem .leaf)))))))) (.call 3 (.var 10)))) .leaf)))))))

def gbe14OwnInnerF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 5 (.fork (.call 2 (.fork (.call 2 (.fork (.var 3) (.call 3 (.var 3)))) (.fork .leaf (.stem (.stem .leaf))))) (.var 1))) .leaf (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.var 8) (.fork (.fork (.var 4) (.var 1)) (.stem .leaf)))) (.fork (.stem .leaf) (.fork (.var 8) (.fork (.fork (.var 2) (.fork (.stem .leaf) (.fork (.var 8) (.fork (.fork (.var 4) (.var 1)) (.stem .leaf))))) (.stem .leaf)))))) (.call 3 (.var 6)))) .leaf)))))

def gbe14OwnBcF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 7 (.fork (.var 3) (.fork (.var 1) (.var 0)))) .leaf (.case (.var 8) (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.var 12) (.fork (.fork (.var 6) (.var 0)) (.stem .leaf)))) (.fork (.stem .leaf) (.fork (.fork (.stem (.fork .leaf (.var 12))) (.fork (.stem (.fork .leaf (.stem (.var 6)))) (Tree.quoteFO gbe14OwnApplyT))) (.fork (.fork (.var 2) (.var 1)) (.stem .leaf)))))) (.call 3 (.var 10)))) (.case (.var 0) (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.fork (.stem (.fork .leaf (.var 13))) (.fork (.stem (.fork .leaf (.stem (.var 7)))) (Tree.quoteFO gbe14OwnApplyT))) (.fork (.fork (.var 3) (.var 2)) (.stem .leaf)))) (.fork (.stem .leaf) (.fork (.var 13) (.fork (.fork (.var 7) (.var 1)) (.stem .leaf)))))) (.call 3 (.var 11)))) .leaf .leaf) .leaf) .leaf)))))))

def gbe14OwnR3F : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.stem (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.var 5) (.fork (.fork (.var 1) (.var 0)) (.stem .leaf)))) .leaf)) (.fork (.stem .leaf) (.fork (.var 5) (.fork (.fork (.var 1) (.var 0)) .leaf))))) (.call 3 (.var 3)))))))

/-- A second literal extension of the program table. -/
def gbe14OwnProg : List Tree.FO := gbe14Prog ++
  [gbe14OwnChkF,gbe14OwnNecF,gbe14OwnReflF,gbe14OwnAccF,gbe14OwnAnyF,gbe14OwnSearchF,
    gbe14OwnLawF,gbe14OwnMonoF,gbe14OwnDistF,gbe14OwnInnerF,gbe14OwnBcF,gbe14OwnR3F]

theorem gbe14OwnProg_agree {f : Nat} {b : Tree.FO} (h : gbe14Prog[f]? = some b) :
    gbe14OwnProg[f]? = some b := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  unfold gbe14OwnProg
  rw [List.getElem?_append_left hf]
  exact h

theorem gbe14OwnLift {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gbe14Prog env e r) : Tree.Run gbe14OwnProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih1 ih2 => exact .caseLeaf ih1 ih2
  | caseStem _ _ ih1 ih2 => exact .caseStem ih1 ih2
  | caseFork _ _ ih1 ih2 => exact .caseFork ih1 ih2
  | call _ h _ ih1 ih2 => exact .call ih1 (gbe14OwnProg_agree h) ih2

theorem gbe14OwnProg_wf : Tree.WFP gbe14OwnProg := by
  intro f b h
  have hall : gbe14OwnProg.all (fun b => gtWfeB gbe14OwnProg.length b 1) = true := by
    decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall b (List.mem_of_getElem? h))

/-- The own-nec mirror computes a fresh evaluation sentence, not an old box. -/
def gbe14OwnNecT (S t kN : Tree) : Tree → Tree
  | .stem (.fork φ cT) =>
    if (gpwLL cT kN).1 then gpwOptT (gbe14OwnQ S kN φ) (gpwSizeB t) else .leaf
  | _ => .leaf

/-- The own-reflection mirror checks the strict cost inequality. -/
def gbe14OwnReflT (S t : Tree) : Tree → Tree
  | .fork kN (.fork φ _) =>
    if (gpwLL kN (gpwSizeB t)).2 then
      gpwOptT (gpwImp (gbe14OwnQ S kN φ) φ) (gpwSizeB t) else .leaf
  | _ => .leaf

/-- Modal-law result with exact binary certificate cost. -/
def gbe14OwnLawT (S t pl : Tree) : Tree :=
  match gbe14OwnLawC S t pl with
  | none => .leaf
  | some (φ,_) => gpwOptT φ (gpwSizeB t)

theorem gbe14OwnLawT_rel (S t pl : Tree) :
    gpwRelO (gbe14OwnLawC S t pl) (gbe14OwnLawT S t pl) := by
  cases h : gbe14OwnLawC S t pl with
  | none => simp [gbe14OwnLawT,h,gpwRelO]
  | some p =>
    obtain ⟨φ,c⟩ := p
    have hc := gbe14OwnLawC_cost h
    exact ⟨gpwSizeB t,by simp [gbe14OwnLawT,h,gpwOptT],by rw [gpwSizeB_val,hc]⟩

def gbe14OwnBcT (S t pl : Tree) : Tree :=
  match gbe14OwnBcC S t pl with
  | none => .leaf
  | some (φ,_) => gpwOptT φ (gpwSizeB t)

theorem gbe14OwnBcT_rel (S t pl : Tree) :
    gpwRelO (gbe14OwnBcC S t pl) (gbe14OwnBcT S t pl) := by
  cases h : gbe14OwnBcC S t pl with
  | none => simp [gbe14OwnBcT,h,gpwRelO]
  | some p =>
    obtain ⟨φ,c⟩ := p
    have hc := gbe14OwnBc_cost h
    exact ⟨gpwSizeB t,by simp [gbe14OwnBcT,h,gpwOptT],by rw [gpwSizeB_val,hc]⟩

def gbe14OwnR3T (S t pl : Tree) : Tree :=
  match gbe14OwnR3C S t pl with
  | none => .leaf
  | some (φ,_) => gpwOptT φ (gpwSizeB t)

theorem gbe14OwnR3T_rel (S t pl : Tree) :
    gpwRelO (gbe14OwnR3C S t pl) (gbe14OwnR3T S t pl) := by
  cases h : gbe14OwnR3C S t pl with
  | none => simp [gbe14OwnR3T,h,gpwRelO]
  | some p =>
    obtain ⟨φ,c⟩ := p
    have hc := gbe14OwnR3_cost h
    exact ⟨gpwSizeB t,by simp [gbe14OwnR3T,h,gpwOptT],by rw [gpwSizeB_val,hc]⟩

/-- Structural own-checker mirror. -/
def gbe14OwnChkT (S : Tree) : Tree → Tree
  | .fork tag pl =>
    if tag = .fork .leaf .leaf then
      match pl with
      | .fork p q => gbe14MP gpbAx (gbe14OwnChkT S p) (gbe14OwnChkT S q)
      | _ => .leaf
    else if tag = .fork .leaf (Tree.num 1) then
      match pl with
      | .fork kN p => gbe14OwnNecT S (.fork tag pl) kN (gbe14OwnChkT S p)
      | _ => .leaf
    else if tag = .fork .leaf (Tree.num 2) then gbe14OwnReflT S (.fork tag pl) pl
    else if tag = .fork .leaf (Tree.num 3) then gbe14OwnLawT S (.fork tag pl) pl
    else if tag = .fork .leaf (Tree.num 4) then gbe14OwnBcT S (.fork tag pl) pl
    else if tag = .fork .leaf (Tree.num 5) then gbe14OwnR3T S (.fork tag pl) pl
    else gbe14ChkT (.fork tag pl)
  | t => gbe14ChkT t

theorem gbe14OwnNecT_rel (S t kN : Tree) {o : Option (Tree × Nat)} {r : Tree}
    (h : gpwRelO o r) : gpwRelO (gbe14OwnNecC S t kN o) (gbe14OwnNecT S t kN r) := by
  cases o with
  | none => have e : r = .leaf := h; subst r; rfl
  | some p =>
    obtain ⟨φ,c⟩ := p
    obtain ⟨cT,rfl,hv⟩ := h
    by_cases hc : c ≤ gpwVal kN
    · simp only [gbe14OwnNecC, hc, ite_true, gbe14OwnNecT, gpwLL_eq, hv,
        gpwOptT]
      exact ⟨_,rfl,gpwSizeB_val t⟩
    · simp only [gbe14OwnNecC, hc, ite_false, gbe14OwnNecT, gpwLL_eq, hv,
        ite_false]
      exact rfl

theorem gbe14OwnReflT_rel (S t pl : Tree) :
    gpwRelO (gbe14OwnReflC S t pl) (gbe14OwnReflT S t pl) := by
  rcases pl with _ | _ | ⟨kN, _ | _ | ⟨φ,w⟩⟩
  all_goals first
    | exact rfl
    | (by_cases hc : gpwVal kN < t.size
       · simp only [gbe14OwnReflC, hc, ite_true, gbe14OwnReflT, gpwLL_eq,
           gpwSizeB_val, gpwOptT]
         exact ⟨_,rfl,gpwSizeB_val t⟩
       · simp only [gbe14OwnReflC, hc, ite_false, gbe14OwnReflT, gpwLL_eq,
           gpwSizeB_val, ite_false]
         exact rfl)

/-- Exact own-checker answers, for every literal search-code parameter. -/
theorem gbe14OwnChkT_rel (S t : Tree) : gpwRelO (gbe14OwnChk S t) (gbe14OwnChkT S t) := by
  cases t with
  | leaf => exact gbe14ChkT_rel .leaf
  | stem t => exact gbe14ChkT_rel (.stem t)
  | fork tag pl =>
    by_cases hm : tag = .fork .leaf .leaf
    · subst tag
      cases pl with
      | leaf => rfl
      | stem p => rfl
      | fork p q =>
        unfold gbe14OwnChk gbe14OwnChkT
        simpa only [ite_true] using gbe14MP_rel (gbe14OwnChkT_rel S p) (gbe14OwnChkT_rel S q)
    · by_cases hn : tag = .fork .leaf (Tree.num 1)
      · subst tag
        cases pl with
        | leaf => rfl
        | stem p => rfl
        | fork kN p =>
          unfold gbe14OwnChk gbe14OwnChkT
          simpa only [hm, ite_false, ite_true] using
            gbe14OwnNecT_rel S (.fork (.fork .leaf (Tree.num 1)) (.fork kN p)) kN
              (gbe14OwnChkT_rel S p)
      · by_cases hr : tag = .fork .leaf (Tree.num 2)
        · subst tag
          unfold gbe14OwnChk gbe14OwnChkT
          simpa only [hm,hn,ite_false,ite_true] using
            gbe14OwnReflT_rel S (.fork (.fork .leaf (Tree.num 2)) pl) pl
        · by_cases hl : tag = .fork .leaf (Tree.num 3)
          · subst tag
            unfold gbe14OwnChk gbe14OwnChkT
            simpa only [hm,hn,hr,ite_false,ite_true] using
              gbe14OwnLawT_rel S (.fork (.fork .leaf (Tree.num 3)) pl) pl
          · by_cases hb : tag = .fork .leaf (Tree.num 4)
            · subst tag
              unfold gbe14OwnChk gbe14OwnChkT
              simpa only [hm,hn,hr,hl,ite_false,ite_true] using
                gbe14OwnBcT_rel S (.fork (.fork .leaf (Tree.num 4)) pl) pl
            · by_cases hd : tag = .fork .leaf (Tree.num 5)
              · subst tag
                unfold gbe14OwnChk gbe14OwnChkT
                simpa only [hm,hn,hr,hl,hb,ite_false,ite_true] using
                  gbe14OwnR3T_rel S (.fork (.fork .leaf (Tree.num 5)) pl) pl
              · unfold gbe14OwnChk gbe14OwnChkT
                simpa only [hm,hn,hr,hl,hb,hd,ite_false] using gbe14ChkT_rel (.fork tag pl)
termination_by t.size
decreasing_by all_goals simp_all only [Tree.size] <;> omega

theorem gbe14OwnChkT_shape (S t : Tree) :
    gbe14OwnChkT S t = .leaf ∨ ∃ φ cT, gbe14OwnChkT S t = .stem (.fork φ cT) := by
  have h := gbe14OwnChkT_rel S t
  cases hc : gbe14OwnChk S t with
  | none => exact Or.inl (by simpa only [hc,gpwRelO] using h)
  | some p =>
    obtain ⟨φ,c⟩ := p
    rw [hc] at h
    obtain ⟨cT,he,_⟩ := h
    exact Or.inr ⟨φ,cT,he⟩

theorem gbe14OwnNec_run (S t kN r : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t (.fork kN r))] gbe14OwnNecF
      (gbe14OwnNecT S t kN r) := by
  cases r with
  | leaf => unfold gbe14OwnNecT gbe14OwnNecF; repeat gpw_nav
  | fork a b => unfold gbe14OwnNecT gbe14OwnNecF; repeat gpw_nav
  | stem u =>
    cases u with
    | leaf => unfold gbe14OwnNecT gbe14OwnNecF; repeat gpw_nav
    | stem u => unfold gbe14OwnNecT gbe14OwnNecF; repeat gpw_nav
    | fork φ cT =>
      have il := gbe14OwnLift (gbe14OldRun (gpwLL_run cT kN).1)
      have iz := gbe14OwnLift (gbe14OldRun (gpwSizeB_run t))
      cases hb : (gpwLL cT kN).1
      · rw [hb] at il
        simp only [gbe14OwnNecT,hb, Bool.false_eq_true,ite_false]
        unfold gbe14OwnNecF
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
      · rw [hb] at il
        simp only [gbe14OwnNecT,hb, ite_true]
        unfold gbe14OwnNecF gbe14OwnQ gpwEv gpwOptT
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav

theorem gbe14OwnRefl_run (S t pl : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t pl)] gbe14OwnReflF (gbe14OwnReflT S t pl) := by
  cases pl with
  | leaf =>
    change Tree.Run gbe14OwnProg _ gbe14OwnReflF .leaf
    unfold gbe14OwnReflF
    repeat gpw_nav
  | stem bad =>
    change Tree.Run gbe14OwnProg _ gbe14OwnReflF .leaf
    unfold gbe14OwnReflF
    repeat gpw_nav
  | fork kN tail =>
    cases tail with
    | leaf =>
      change Tree.Run gbe14OwnProg _ gbe14OwnReflF .leaf
      unfold gbe14OwnReflF
      repeat gpw_nav
    | stem bad =>
      change Tree.Run gbe14OwnProg _ gbe14OwnReflF .leaf
      unfold gbe14OwnReflF
      repeat gpw_nav
    | fork φ w =>
      have il := gbe14OwnLift (gbe14OldRun (gpwLL_run kN (gpwSizeB t)).2)
      have iz := gbe14OwnLift (gbe14OldRun (gpwSizeB_run t))
      cases hb : (gpwLL kN (gpwSizeB t)).2
      · rw [hb] at il
        simp only [gbe14OwnReflT,hb,Bool.false_eq_true,ite_false]
        unfold gbe14OwnReflF
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
      · rw [hb] at il
        simp only [gbe14OwnReflT,hb,ite_true]
        unfold gbe14OwnReflF gbe14OwnQ gpwEv gpwImp gpwOptT
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav

theorem gbe14OwnMono_run (S t args : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t args)] gbe14OwnMonoF
      (gbe14OwnLawT S t (.fork .leaf args)) := by
  cases args with
  | leaf =>
    change Tree.Run gbe14OwnProg _ gbe14OwnMonoF .leaf
    unfold gbe14OwnMonoF
    repeat gpw_nav
  | stem bad =>
    change Tree.Run gbe14OwnProg _ gbe14OwnMonoF .leaf
    unfold gbe14OwnMonoF
    repeat gpw_nav
  | fork a tail =>
    cases tail with
    | leaf =>
      change Tree.Run gbe14OwnProg _ gbe14OwnMonoF .leaf
      unfold gbe14OwnMonoF
      repeat gpw_nav
    | stem bad =>
      change Tree.Run gbe14OwnProg _ gbe14OwnMonoF .leaf
      unfold gbe14OwnMonoF
      repeat gpw_nav
    | fork b φ =>
      have il := gbe14OwnLift (gbe14OldRun (gpwLL_run a b).1)
      have iz := gbe14OwnLift (gbe14OldRun (gpwSizeB_run t))
      rw [gpwLL_eq] at il
      by_cases hcond : gpwVal a ≤ gpwVal b
      · rw [decide_eq_true hcond] at il
        simp only [gbe14OwnLawT,gbe14OwnLawC,hcond,ite_true]
        unfold gbe14OwnMonoF gpwOptT gbe14OwnQ gpwImp gpwEv
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
      · rw [decide_eq_false hcond] at il
        simp only [gbe14OwnLawT,gbe14OwnLawC,hcond,ite_false]
        unfold gbe14OwnMonoF
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav

theorem gbe14OwnDist_run (S t args : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t args)] gbe14OwnDistF
      (gbe14OwnLawT S t (.fork (.stem .leaf) args)) := by
  cases args with
  | leaf =>
    change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
    unfold gbe14OwnDistF
    repeat gpw_nav
  | stem bad =>
    change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
    unfold gbe14OwnDistF
    repeat gpw_nav
  | fork a tail =>
    cases tail with
    | leaf =>
      change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
      unfold gbe14OwnDistF
      repeat gpw_nav
    | stem bad =>
      change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
      unfold gbe14OwnDistF
      repeat gpw_nav
    | fork b tail2 =>
      cases tail2 with
      | leaf =>
        change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
        unfold gbe14OwnDistF
        repeat gpw_nav
      | stem bad =>
        change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
        unfold gbe14OwnDistF
        repeat gpw_nav
      | fork c tail3 =>
        cases tail3 with
        | leaf =>
          change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
          unfold gbe14OwnDistF
          repeat gpw_nav
        | stem bad =>
          change Tree.Run gbe14OwnProg _ gbe14OwnDistF .leaf
          unfold gbe14OwnDistF
          repeat gpw_nav
        | fork φ ψ =>
          have i1 := gbe14OwnLift (gbe14OldRun (gpwAdd_run a b))
          have i2 := gbe14OwnLift (gbe14OldRun (gpwAdd_run (gpwAdd a b) gpwFive))
          have il := gbe14OwnLift (gbe14OldRun (gpwLL_run (gpwAdd (gpwAdd a b) gpwFive) c).1)
          have iz := gbe14OwnLift (gbe14OldRun (gpwSizeB_run t))
          simp only [gpwLL_eq,gpwAdd_val,gpwFive,gpwVal] at il
          by_cases hcond : gpwVal a + gpwVal b + 5 ≤ gpwVal c
          · rw [decide_eq_true hcond] at il
            simp only [gbe14OwnLawT,gbe14OwnLawC,hcond,ite_true]
            unfold gbe14OwnDistF gpwOptT gbe14OwnQ gpwImp gpwEv
            repeat gpw_nav
            gpw_call il
            repeat gpw_nav
          · rw [decide_eq_false hcond] at il
            simp only [gbe14OwnLawT,gbe14OwnLawC,hcond,ite_false]
            unfold gbe14OwnDistF
            repeat gpw_nav
            gpw_call il
            repeat gpw_nav

theorem gbe14OwnInner_run (S t args : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t args)] gbe14OwnInnerF
      (gbe14OwnLawT S t (.fork (.stem (.stem .leaf)) args)) := by
  cases args with
  | leaf =>
    change Tree.Run gbe14OwnProg _ gbe14OwnInnerF .leaf
    unfold gbe14OwnInnerF
    repeat gpw_nav
  | stem bad =>
    change Tree.Run gbe14OwnProg _ gbe14OwnInnerF .leaf
    unfold gbe14OwnInnerF
    repeat gpw_nav
  | fork a tail =>
    cases tail with
    | leaf =>
      change Tree.Run gbe14OwnProg _ gbe14OwnInnerF .leaf
      unfold gbe14OwnInnerF
      repeat gpw_nav
    | stem bad =>
      change Tree.Run gbe14OwnProg _ gbe14OwnInnerF .leaf
      unfold gbe14OwnInnerF
      repeat gpw_nav
    | fork e φ =>
      have ia := gbe14OwnLift (gbe14OldRun (gpwSizeB_run a))
      have i1 := gbe14OwnLift (gbe14OldRun (gpwAdd_run a (gpwSizeB a)))
      have i2 := gbe14OwnLift (gbe14OldRun (gpwAdd_run (gpwAdd a (gpwSizeB a)) (.fork .leaf (.stem (.stem .leaf)))))
      have il := gbe14OwnLift (gbe14OldRun (gpwLL_run (gpwAdd (gpwAdd a (gpwSizeB a)) (.fork .leaf (.stem (.stem .leaf)))) e).1)
      have iz := gbe14OwnLift (gbe14OldRun (gpwSizeB_run t))
      simp only [gpwLL_eq,gpwAdd_val,gpwSizeB_val,gpwVal] at il
      by_cases hcond : gpwVal a + a.size + 6 ≤ gpwVal e
      · rw [decide_eq_true hcond] at il
        simp only [gbe14OwnLawT,gbe14OwnLawC,hcond,ite_true]
        unfold gbe14OwnInnerF gpwOptT gbe14OwnQ gpwImp gpwEv
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav
      · rw [decide_eq_false hcond] at il
        simp only [gbe14OwnLawT,gbe14OwnLawC,hcond,ite_false]
        unfold gbe14OwnInnerF
        repeat gpw_nav
        gpw_call il
        repeat gpw_nav

theorem gbe14OwnLaw_run (S t pl : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t pl)] gbe14OwnLawF (gbe14OwnLawT S t pl) := by
  cases pl with
  | leaf => simp only [gbe14OwnLawT,gbe14OwnLawC]; unfold gbe14OwnLawF; repeat gpw_nav
  | stem pl => simp only [gbe14OwnLawT,gbe14OwnLawC]; unfold gbe14OwnLawF; repeat gpw_nav
  | fork kind args =>
    cases kind with
    | leaf =>
      have h := gbe14OwnMono_run S t args
      unfold gbe14OwnLawF
      repeat gpw_nav
    | fork a b => simp only [gbe14OwnLawT,gbe14OwnLawC]; unfold gbe14OwnLawF; repeat gpw_nav
    | stem u =>
      cases u with
      | leaf =>
        have h := gbe14OwnDist_run S t args
        unfold gbe14OwnLawF
        repeat gpw_nav
      | fork a b => simp only [gbe14OwnLawT,gbe14OwnLawC]; unfold gbe14OwnLawF; repeat gpw_nav
      | stem v =>
        cases v with
        | leaf =>
          have h := gbe14OwnInner_run S t args
          unfold gbe14OwnLawF
          repeat gpw_nav
        | stem v => simp only [gbe14OwnLawT,gbe14OwnLawC]; unfold gbe14OwnLawF; repeat gpw_nav
        | fork a b => simp only [gbe14OwnLawT,gbe14OwnLawC]; unfold gbe14OwnLawF; repeat gpw_nav

theorem gbe14OwnBc_run (S t pl : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t pl)] gbe14OwnBcF (gbe14OwnBcT S t pl) := by
  cases pl with
  | leaf =>
    change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
    unfold gbe14OwnBcF
    repeat gpw_nav
  | stem bad =>
    change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
    unfold gbe14OwnBcF
    repeat gpw_nav
  | fork dir rest2 =>
    cases rest2 with
    | leaf =>
      change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
      unfold gbe14OwnBcF
      repeat gpw_nav
    | stem bad =>
      change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
      unfold gbe14OwnBcF
      repeat gpw_nav
    | fork kN rest3 =>
      cases rest3 with
      | leaf =>
        change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
        unfold gbe14OwnBcF
        repeat gpw_nav
      | stem bad =>
        change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
        unfold gbe14OwnBcF
        repeat gpw_nav
      | fork n rest4 =>
        cases rest4 with
        | leaf =>
          change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
          unfold gbe14OwnBcF
          repeat gpw_nav
        | stem bad =>
          change Tree.Run gbe14OwnProg _ gbe14OwnBcF .leaf
          unfold gbe14OwnBcF
          repeat gpw_nav
        | fork f x =>
          have iap := gbe14OwnLift (gbe14OldRun (gpwAp_run n f x))
          have iz := gbe14OwnLift (gbe14OldRun (gpwSizeB_run t))
          have hquote : ∀ env, Tree.Run gbe14OwnProg env (Tree.quoteFO gbe14OwnApplyT) gbe14OwnApplyT :=
            fun env => Tree.quoteFO_run _ env _
          cases he : Tree.ap (gpwFuel n) f x with
          | none =>
            rw [he] at iap
            simp only [gbe14OwnBcT,gbe14OwnBcC,he]
            unfold gbe14OwnBcF
            repeat gpw_nav
            gpw_call iap
            repeat gpw_nav
          | some φ =>
            rw [he] at iap
            cases dir with
            | leaf =>
              simp only [gbe14OwnBcT,gbe14OwnBcC,he]
              unfold gbe14OwnBcF gpwOptT gpwImp gpwEv gbe14OwnComputedQ gbe14OwnComputedT gfbComp
              repeat gpw_nav
              gpw_call iap
              repeat first | exact hquote _ | gpw_nav
            | fork a b =>
              simp only [gbe14OwnBcT,gbe14OwnBcC,he]
              unfold gbe14OwnBcF
              repeat gpw_nav
              gpw_call iap
              repeat gpw_nav
            | stem u =>
              cases u with
              | leaf =>
                simp only [gbe14OwnBcT,gbe14OwnBcC,he]
                unfold gbe14OwnBcF gpwOptT gpwImp gpwEv gbe14OwnComputedQ gbe14OwnComputedT gfbComp
                repeat gpw_nav
                gpw_call iap
                repeat first | exact hquote _ | gpw_nav
              | stem u =>
                simp only [gbe14OwnBcT,gbe14OwnBcC,he]
                unfold gbe14OwnBcF
                repeat gpw_nav
                gpw_call iap
                repeat gpw_nav
              | fork a b =>
                simp only [gbe14OwnBcT,gbe14OwnBcC,he]
                unfold gbe14OwnBcF
                repeat gpw_nav
                gpw_call iap
                repeat gpw_nav

theorem gbe14OwnR3_run (S t pl : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork t pl)] gbe14OwnR3F (gbe14OwnR3T S t pl) := by
  cases pl with
  | leaf =>
    change Tree.Run gbe14OwnProg _ gbe14OwnR3F .leaf
    unfold gbe14OwnR3F
    repeat gpw_nav
  | stem p =>
    change Tree.Run gbe14OwnProg _ gbe14OwnR3F .leaf
    unfold gbe14OwnR3F
    repeat gpw_nav
  | fork kN φ =>
    have iz := gbe14OwnLift (gbe14OldRun (gpwSizeB_run t))
    simp only [gbe14OwnR3T,gbe14OwnR3C]
    unfold gbe14OwnR3F gpwOptT gbe14OwnQ gpwEv gpwImp Tree.tt Tree.ff
    repeat gpw_nav

/-- The entire own checker runs, without evaluating any own search recursively. -/
theorem gbe14OwnChkT_run (S t : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork gbe14Data t)] gbe14OwnChkF (gbe14OwnChkT S t) := by
  have old := gbe14OwnLift (gbe14ChkT_run t)
  cases t with
  | leaf => unfold gbe14OwnChkF gbe14Data; repeat gpw_nav
  | stem t => unfold gbe14OwnChkF gbe14Data; repeat gpw_nav
  | fork tag pl =>
    have ie1 := gbe14OwnLift (gbe14OldRun (gpwEq_run tag (.fork .leaf .leaf)))
    have ie2 := gbe14OwnLift (gbe14OldRun (gpwEq_run tag (.fork .leaf (Tree.num 1))))
    have ie3 := gbe14OwnLift (gbe14OldRun (gpwEq_run tag (.fork .leaf (Tree.num 2))))
    have ie4 := gbe14OwnLift (gbe14OldRun (gpwEq_run tag (.fork .leaf (Tree.num 3))))
    have ie5 := gbe14OwnLift (gbe14OldRun (gpwEq_run tag (.fork .leaf (Tree.num 4))))
    have ie6 := gbe14OwnLift (gbe14OldRun (gpwEq_run tag (.fork .leaf (Tree.num 5))))
    by_cases hm : tag = .fork .leaf .leaf
    · subst tag
      rw [decide_eq_true (rfl : Tree.fork Tree.leaf Tree.leaf = .fork .leaf .leaf)] at ie1
      unfold gbe14OwnChkT
      simp only [ite_true]
      cases pl with
      | leaf =>
        change Tree.Run gbe14OwnProg _ gbe14OwnChkF .leaf
        unfold gbe14OwnChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
      | stem p =>
        change Tree.Run gbe14OwnProg _ gbe14OwnChkF .leaf
        unfold gbe14OwnChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
      | fork p q =>
        have ip := gbe14OwnChkT_run S p
        have iq := gbe14OwnChkT_run S q
        have im := gbe14OwnLift (gbe14MP_run gpbAx (gbe14OwnChkT S p) (gbe14OwnChkT S q))
        unfold gbe14OwnChkF gbe14Data
        repeat gpw_nav
        gpw_call ie1
        repeat gpw_nav
    · rw [decide_eq_false hm] at ie1
      by_cases hn : tag = .fork .leaf (Tree.num 1)
      · subst tag
        rw [decide_eq_true (rfl : Tree.fork Tree.leaf (Tree.num 1) = .fork .leaf (Tree.num 1))] at ie2
        unfold gbe14OwnChkT
        simp only [hm,ite_false,ite_true]
        cases pl with
        | leaf =>
          change Tree.Run gbe14OwnProg _ gbe14OwnChkF .leaf
          unfold gbe14OwnChkF gbe14Data
          repeat gpw_nav
          gpw_call ie1
          repeat gpw_nav
          gpw_call ie2
          repeat gpw_nav
        | stem p =>
          change Tree.Run gbe14OwnProg _ gbe14OwnChkF .leaf
          unfold gbe14OwnChkF gbe14Data
          repeat gpw_nav
          gpw_call ie1
          repeat gpw_nav
          gpw_call ie2
          repeat gpw_nav
        | fork kN p =>
          have ip := gbe14OwnChkT_run S p
          have inc := gbe14OwnNec_run S (.fork (.fork .leaf (Tree.num 1)) (.fork kN p)) kN (gbe14OwnChkT S p)
          unfold gbe14OwnChkF gbe14Data
          repeat gpw_nav
          gpw_call ie1
          repeat gpw_nav
          gpw_call ie2
          repeat gpw_nav
      · rw [decide_eq_false hn] at ie2
        by_cases hr : tag = .fork .leaf (Tree.num 2)
        · subst tag
          rw [decide_eq_true (rfl : Tree.fork Tree.leaf (Tree.num 2) = .fork .leaf (Tree.num 2))] at ie3
          have ir := gbe14OwnRefl_run S (.fork (.fork .leaf (Tree.num 2)) pl) pl
          unfold gbe14OwnChkT
          simp only [hm,hn,ite_false,ite_true]
          unfold gbe14OwnChkF gbe14Data
          repeat gpw_nav
          gpw_call ie1
          repeat gpw_nav
          gpw_call ie2
          repeat gpw_nav
          gpw_call ie3
          repeat gpw_nav
        · rw [decide_eq_false hr] at ie3
          by_cases hl : tag = .fork .leaf (Tree.num 3)
          · subst tag
            rw [decide_eq_true (rfl : Tree.fork Tree.leaf (Tree.num 3) = .fork .leaf (Tree.num 3))] at ie4
            have il := gbe14OwnLaw_run S (.fork (.fork .leaf (Tree.num 3)) pl) pl
            unfold gbe14OwnChkT
            simp only [hm,hn,hr,ite_false,ite_true]
            unfold gbe14OwnChkF gbe14Data
            repeat gpw_nav
            gpw_call ie1
            repeat gpw_nav
            gpw_call ie2
            repeat gpw_nav
            gpw_call ie3
            repeat gpw_nav
            gpw_call ie4
            repeat gpw_nav
          · rw [decide_eq_false hl] at ie4
            by_cases hb : tag = .fork .leaf (Tree.num 4)
            · subst tag
              rw [decide_eq_true (rfl : Tree.fork Tree.leaf (Tree.num 4) = .fork .leaf (Tree.num 4))] at ie5
              have ib := gbe14OwnBc_run S (.fork (.fork .leaf (Tree.num 4)) pl) pl
              unfold gbe14OwnChkT
              simp only [hm,hn,hr,hl,ite_false,ite_true]
              unfold gbe14OwnChkF gbe14Data
              repeat gpw_nav
              gpw_call ie1
              repeat gpw_nav
              gpw_call ie2
              repeat gpw_nav
              gpw_call ie3
              repeat gpw_nav
              gpw_call ie4
              repeat gpw_nav
              gpw_call ie5
              repeat gpw_nav
            · rw [decide_eq_false hb] at ie5
              by_cases hd : tag = .fork .leaf (Tree.num 5)
              · subst tag
                rw [decide_eq_true (rfl : Tree.fork Tree.leaf (Tree.num 5) = .fork .leaf (Tree.num 5))] at ie6
                have id := gbe14OwnR3_run S (.fork (.fork .leaf (Tree.num 5)) pl) pl
                unfold gbe14OwnChkT
                simp only [hm,hn,hr,hl,hb,ite_false,ite_true]
                unfold gbe14OwnChkF gbe14Data
                repeat gpw_nav
                gpw_call ie1
                repeat gpw_nav
                gpw_call ie2
                repeat gpw_nav
                gpw_call ie3
                repeat gpw_nav
                gpw_call ie4
                repeat gpw_nav
                gpw_call ie5
                repeat gpw_nav
                gpw_call ie6
                repeat gpw_nav
              · rw [decide_eq_false hd] at ie6
                unfold gbe14OwnChkT
                simp only [hm,hn,hr,hl,hb,hd,ite_false]
                unfold gbe14OwnChkF gbe14Data
                repeat gpw_nav
                gpw_call ie1
                repeat gpw_nav
                gpw_call ie2
                repeat gpw_nav
                gpw_call ie3
                repeat gpw_nav
                gpw_call ie4
                repeat gpw_nav
                gpw_call ie5
                repeat gpw_nav
                gpw_call ie6
                repeat gpw_nav
termination_by t.size
decreasing_by all_goals simp_all only [Tree.size] <;> omega
/-- Acceptance at an arbitrary binary grade. -/
def gbe14OwnAccB (S kN t φ : Tree) : Bool :=
  match gbe14OwnChkT S t with
  | .stem (.fork ψ cT) => decide (ψ = φ) && (gpwLL cT kN).1
  | _ => false

theorem gbe14OwnAcc_run (S kN t φ : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork gbe14Data (.fork kN (.fork t φ)))]
      gbe14OwnAccF (gtBool (gbe14OwnAccB S kN t φ)) := by
  have ic := gbe14OwnChkT_run S t
  rcases gbe14OwnChkT_shape S t with h | ⟨ψ,cT,h⟩
  · rw [h] at ic
    simp only [gbe14OwnAccB,h]
    unfold gbe14OwnAccF
    repeat gpw_nav
    gpw_call ic
    repeat gpw_nav
  · rw [h] at ic
    have ie := gbe14OwnLift (gbe14OldRun (gpwEq_run ψ φ))
    have il := gbe14OwnLift (gbe14OldRun (gpwLL_run cT kN).1)
    by_cases he : ψ = φ
    · rw [decide_eq_true he] at ie
      simp only [gbe14OwnAccB,h,decide_eq_true he,Bool.true_and]
      unfold gbe14OwnAccF
      repeat gpw_nav
      gpw_call ic
      repeat gpw_nav
      gpw_call ie
      repeat gpw_nav
    · rw [decide_eq_false he] at ie
      simp only [gbe14OwnAccB,h,decide_eq_false he,Bool.false_and]
      unfold gbe14OwnAccF
      repeat gpw_nav
      gpw_call ic
      repeat gpw_nav
      gpw_call ie
      repeat gpw_nav

/-- Exact acceptance, using rules rather than any correctness assumption. -/
theorem gbe14OwnAcc_iff {S kN t φ : Tree} :
    gbe14OwnAccB S kN t φ = true ↔ ∃ c, gbe14OwnR S t φ c ∧ c ≤ gpwVal kN := by
  have hr := gbe14OwnChkT_rel S t
  constructor
  · intro h
    cases hc : gbe14OwnChk S t with
    | none =>
      rw [hc] at hr
      have he : gbe14OwnChkT S t = .leaf := hr
      simp [gbe14OwnAccB,he] at h
    | some p =>
      obtain ⟨ψ,c⟩ := p
      rw [hc] at hr
      obtain ⟨cT,he,hv⟩ := hr
      simp only [gbe14OwnAccB,he,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨rfl,hk⟩ := h
      rw [gpwLL_eq] at hk
      have hle := of_decide_eq_true hk
      exact ⟨c,gbe14OwnR_of_chk S t _ c hc,by omega⟩
  · rintro ⟨c,h,hk⟩
    rw [gbe14OwnChk_of_R h] at hr
    obtain ⟨cT,he,hv⟩ := hr
    simp [gbe14OwnAccB,he,gpwLL_eq,hv,hk]

theorem gbe14OwnAny_run (S kN φ : Tree) : ∀ l : List Tree,
    Tree.Run gbe14OwnProg [.fork S (.fork gbe14Data (.fork kN (.fork φ (Tree.encEnv l))))]
      gbe14OwnAnyF (gtBool (l.any (fun t => gbe14OwnAccB S kN t φ)))
  | [] => by unfold gbe14OwnAnyF; repeat gpw_nav
  | t :: r => by
    have ia := gbe14OwnAcc_run S kN t φ
    have ih := gbe14OwnAny_run S kN φ r
    cases hb : gbe14OwnAccB S kN t φ
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.false_or]
      unfold gbe14OwnAnyF
      repeat gpw_nav
      gpw_call ia
      repeat gpw_nav
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.true_or]
      unfold gbe14OwnAnyF
      repeat gpw_nav
      gpw_call ia
      repeat gpw_nav

def gbe14OwnSearchB (S kN φ : Tree) : Bool :=
  (gpwAll (gpwVal kN)).any (fun t => gbe14OwnAccB S kN t φ)

theorem gbe14OwnSearchB_iff {S kN φ : Tree} :
    gbe14OwnSearchB S kN φ = true ↔ gbe14OwnPrv S (gpwVal kN) φ := by
  constructor
  · intro h
    obtain ⟨t,_,ht⟩ := List.any_eq_true.1 h
    obtain ⟨c,hc,hk⟩ := gbe14OwnAcc_iff.1 ht
    exact ⟨t,c,hc,hk⟩
  · rintro ⟨t,c,hc,hk⟩
    apply List.any_eq_true.2
    refine ⟨t,gpwAll_complete _ _ ?_,gbe14OwnAcc_iff.2 ⟨c,hc,hk⟩⟩
    rw [← gbe14OwnR_size hc]
    exact hk

theorem gbe14OwnSearch_run (S kN φ : Tree) :
    Tree.Run gbe14OwnProg [.fork S (.fork gbe14Data (.fork kN φ))] gbe14OwnSearchF
      (gtBool (gbe14OwnSearchB S kN φ)) := by
  have iall := gbe14OwnLift (gbe14OldRun (gpwAll_run (gpwVal kN) kN rfl))
  have iany := gbe14OwnAny_run S kN φ (gpwAll (gpwVal kN))
  unfold gbe14OwnSearchF
  repeat gpw_nav

/-- The compiled search body, before tying its literal own-code parameter. -/
def gbe14OwnCoreT : Tree := Tree.fxEntry gbe14OwnProg 31

theorem gbe14OwnCore_eval (S kN φ : Tree) :
    Tree.Eval gbe14OwnCoreT (.fork S (.fork gbe14Data (.fork kN φ)))
      (gtBool (gbe14OwnSearchB S kN φ)) :=
  ((Tree.fxCompile_exact gbe14OwnProg gbe14OwnProg_wf
    (f := 31) (body := gbe14OwnSearchF) rfl).2 _ _).1 (gbe14OwnSearch_run S kN φ)

/-- The template reconstructs its actual search tree from its own template code. -/
def gbe14OwnBody : Tree.Expr (Option (Option Empty)) :=
  .app (.const gbe14OwnCoreT)
    (gpvMkF (gfbSelfE (.var none))
      (gpvMkF (.const gbe14Data) (.var (some none))))

def gbe14OwnW : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs gbe14OwnBody)

/-- **The explicit literal code fixed point**, with no choice or postulated equality. -/
def gbe14OwnSearchT : Tree := gfbSelf gbe14OwnW

/-- The own code passed to the checker is literally `gbe14OwnSearchT`. -/
theorem gbe14OwnFixed (q r : Tree) :
    Tree.Eval gbe14OwnSearchT q r ↔
      Tree.Eval gbe14OwnCoreT (.fork gbe14OwnSearchT (.fork gbe14Data q)) r := by
  have h1 : Tree.Eval gbe14OwnW q (Tree.Expr.lam (Tree.Expr.ext gfbE0 q) gbe14OwnBody) :=
    Tree.Expr.lam_spec (Tree.Expr.lam_ev _ _)
  constructor
  · intro h
    unfold gbe14OwnSearchT gfbSelf at h
    cases h with
    | s hw hk hb =>
      cases hk
      have he := Tree.Eval.det hw h1
      subst he
      have ev := Tree.Expr.lam_spec_conv hb
      cases ev with
      | app hf ha hr =>
        cases hf
        have harg : Tree.Expr.Ev (Tree.Expr.ext (Tree.Expr.ext gfbE0 q) gbe14OwnW)
            (gpvMkF (gfbSelfE (.var none)) (gpvMkF (.const gbe14Data) (.var (some none))))
            (.fork gbe14OwnSearchT (.fork gbe14Data q)) :=
          (gpvMkF_ev (gfbSelfE_ev (Tree.Expr.EvC.var none))
            (gpvMkF_ev (Tree.Expr.EvC.const gbe14Data) (Tree.Expr.EvC.var (some none)))).ev
        have he := Tree.Expr.Ev.det ha harg
        subst he
        exact hr
  · intro h
    have harg : Tree.Expr.Ev (Tree.Expr.ext (Tree.Expr.ext gfbE0 q) gbe14OwnW)
        (gpvMkF (gfbSelfE (.var none)) (gpvMkF (.const gbe14Data) (.var (some none))))
        (.fork gbe14OwnSearchT (.fork gbe14Data q)) :=
      (gpvMkF_ev (gfbSelfE_ev (Tree.Expr.EvC.var none))
        (gpvMkF_ev (Tree.Expr.EvC.const gbe14Data) (Tree.Expr.EvC.var (some none)))).ev
    have h2 : Tree.Eval (Tree.Expr.lam (Tree.Expr.ext gfbE0 q) gbe14OwnBody) gbe14OwnW r :=
      Tree.Expr.lam_spec (Tree.Expr.Ev.app (Tree.Expr.Ev.const gbe14OwnCoreT) harg h)
    exact Tree.Eval.s h1 (Tree.Eval.k gbe14OwnW q) h2

/-- Own search computes exactly its finite structural checker search. -/
theorem gbe14OwnSearch_eval (kN φ : Tree) :
    Tree.Eval gbe14OwnSearchT (.fork kN φ) (gtBool (gbe14OwnSearchB gbe14OwnSearchT kN φ)) :=
  (gbe14OwnFixed _ _).2 (gbe14OwnCore_eval gbe14OwnSearchT kN φ)

/-- Exact output even for malformed outer own queries. -/
def gbe14OwnSearchOut : Tree → Tree
  | .fork kN φ => gtBool (gbe14OwnSearchB gbe14OwnSearchT kN φ)
  | _ => Tree.ff

theorem gbe14OwnSearch_all (q : Tree) :
    Tree.Eval gbe14OwnSearchT q (gbe14OwnSearchOut q) := by
  apply (gbe14OwnFixed _ _).2
  cases q with
  | leaf =>
    apply ((Tree.fxCompile_exact gbe14OwnProg gbe14OwnProg_wf
      (f := 31) (body := gbe14OwnSearchF) rfl).2 _ _).1
    unfold gbe14OwnSearchF
    repeat gpw_nav
  | stem q =>
    apply ((Tree.fxCompile_exact gbe14OwnProg gbe14OwnProg_wf
      (f := 31) (body := gbe14OwnSearchF) rfl).2 _ _).1
    unfold gbe14OwnSearchF
    repeat gpw_nav
  | fork kN φ => exact gbe14OwnCore_eval gbe14OwnSearchT kN φ

/-- The actual own search is boolean and total on every input tree. -/
theorem gbe14OwnSearch_total (q : Tree) :
    Tree.Eval gbe14OwnSearchT q Tree.tt ∨ Tree.Eval gbe14OwnSearchT q Tree.ff := by
  have h := gbe14OwnSearch_all q
  cases q with
  | leaf => exact Or.inr h
  | stem q => exact Or.inr h
  | fork kN φ =>
    cases hb : gbe14OwnSearchB gbe14OwnSearchT kN φ
    · exact Or.inr (by simpa only [gbe14OwnSearchOut,hb,gtBool,Tree.ff] using h)
    · exact Or.inl (by simpa only [gbe14OwnSearchOut,hb,gtBool,Tree.tt] using h)

/-- **The final own box has exactly the new checker's bounded provability.** -/
theorem gbe14OwnSearch_tt (kN φ : Tree) :
    Tree.Eval gbe14OwnSearchT (.fork kN φ) Tree.tt ↔
      gbe14OwnPrv gbe14OwnSearchT (gpwVal kN) φ := by
  constructor
  · intro h
    have he := Tree.Eval.det h (gbe14OwnSearch_eval kN φ)
    cases hb : gbe14OwnSearchB gbe14OwnSearchT kN φ with
    | false => rw [hb] at he; cases he
    | true => exact gbe14OwnSearchB_iff.1 hb
  · intro h
    have he := gbe14OwnSearch_eval kN φ
    rw [gbe14OwnSearchB_iff.2 h] at he
    exact he

theorem gbe14OwnSearch_ff (kN φ : Tree) :
    Tree.Eval gbe14OwnSearchT (.fork kN φ) Tree.ff ↔
      ¬ gbe14OwnPrv gbe14OwnSearchT (gpwVal kN) φ := by
  constructor
  · intro h hp
    have he := Tree.Eval.det (gbe14OwnSearch_tt _ _ |>.2 hp) h
    cases he
  · intro h
    have he := gbe14OwnSearch_eval kN φ
    cases hb : gbe14OwnSearchB gbe14OwnSearchT kN φ
    · exact by simpa only [hb,gtBool,Tree.ff] using he
    · exact absurd (gbe14OwnSearchB_iff.1 hb) h

/-- **Guarded soundness of the actual own checker**, after solving the code fixed point. -/
theorem gbe14OwnSound {k : Nat} {φ : Tree}
    (h : gbe14OwnPrv gbe14OwnSearchT k φ) : gpwTrue gpbAx φ :=
  gbe14OwnSound_of_search gbe14OwnSearchT gbe14OwnSearch_tt gbe14OwnSearch_total h

theorem gbe14OwnConsistent (k : Nat) : ¬ gbe14OwnPrv gbe14OwnSearchT k .leaf :=
  fun h => gbe14OwnSound h

end Gat
end TreeCalculus

/-
# Structural tree mirror of the indexed certificate checker

**`gh14ChkT_rel`** connects every raw certificate to the checker result,
including malformed index and payload encodings. The inherited checker is
run with the literal indexed search adapter. New reflection and inclusion
compare actual binary grades, and successful results retain exact full size.

Not proved here. This mirror is compiled by the subsequent program module;
its total Lean recursion is not itself an operational runtime theorem.
-/
import TreeCalculus.GatCrossConcreteCheck

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gh14InclGrade (a φ : Tree) : Tree :=
  gpwAdd (gpwAdd (gpwAdd a a) (gpwAdd (gpwSizeB a) (gpwSizeB a)))
    (gpwAdd (gpwSizeB φ) (gpwN 30))

theorem gh14InclGrade_val (a φ : Tree) :
    gpwVal (gh14InclGrade a φ)=2*gpwVal a+2*a.size+φ.size+30 := by
  simp only [gh14InclGrade,gpwAdd_val,gpwSizeB_val,gpwVal_N]
  omega

def gh14ReflT (S t : Tree) : Tree → Tree
  | .fork jN (.fork kN (.fork φ w)) =>
    match gh14Decode jN with
    | some j => gbe14OwnReflT (gh14SearchOf S j) t (.fork kN (.fork φ w))
    | none => .leaf
  | _ => .leaf

def gh14InclT (S : Tree) (i : Bool) (t : Tree) : Tree → Tree
  | .fork jN (.fork a (.fork b φ)) =>
    match gh14Decode jN with
    | some j =>
      if (gpwLL (gh14InclGrade a φ) b).1 then
        gpwOptT (gpwImp (gh14Q S j a φ) (gh14Q S i b φ)) (gpwSizeB t) else .leaf
    | none => .leaf
  | _ => .leaf

def gh14DispatchC (S : Tree) (i : Bool) (t : Tree) : Option (Tree × Nat) :=
  match t with
  | .leaf => some (gh14Private i,1)
  | .stem (.fork jN (.fork kN p)) =>
    match gh14Decode jN with
    | some j => gbe14OwnNecC (gh14SearchOf S j) t kN (gh14Chk S j p)
    | none => none
  | .fork tag pl =>
    if tag=.fork .leaf .leaf then
      match pl with
      | .fork p q => gpwMPC (gh14Chk S i p) (gh14Chk S i q)
      | _ => none
    else if tag=.fork .leaf (Tree.num 1) then
      match pl with
      | .fork kN p => gbe14OwnNecC (gh14SearchOf S i) t kN (gh14Chk S i p)
      | _ => none
    else if tag=gh14CrossTag then gh14ReflC S t pl
    else if tag=gh14InclTag then gh14InclC S i t pl
    else none
  | _ => none

mutual
def gh14ChkT (S : Tree) (i : Bool) (t : Tree) : Tree :=
  match gbe14OwnChkT (gh14SearchOf S i) t with
  | .leaf => gh14DispatchT S i t
  | .stem u => .stem u
  | .fork _ _ => .leaf
termination_by (t.size,1)
decreasing_by exact Prod.Lex.right _ (by omega)

def gh14DispatchT (S : Tree) (i : Bool) (t : Tree) : Tree :=
  match t with
  | .leaf => gpwOptT (gh14Private i) (.stem .leaf)
  | .stem (.fork jN (.fork kN p)) =>
    match gh14Decode jN with
    | some j => gbe14OwnNecT (gh14SearchOf S j) t kN (gh14ChkT S j p)
    | none => .leaf
  | .fork tag pl =>
    if tag=.fork .leaf .leaf then
      match pl with
      | .fork p q => gbe14MP gpbAx (gh14ChkT S i p) (gh14ChkT S i q)
      | _ => .leaf
    else if tag=.fork .leaf (Tree.num 1) then
      match pl with
      | .fork kN p => gbe14OwnNecT (gh14SearchOf S i) t kN (gh14ChkT S i p)
      | _ => .leaf
    else if tag=gh14CrossTag then gh14ReflT S t pl
    else if tag=gh14InclTag then gh14InclT S i t pl
    else .leaf
  | _ => .leaf
termination_by (t.size,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_all only [Tree.size];omega)
end

theorem gh14ReflT_rel (S t pl : Tree) : gpwRelO (gh14ReflC S t pl) (gh14ReflT S t pl) := by
  rcases pl with _ | _ | ⟨jN,_ | _ | ⟨kN,_ | _ | ⟨φ,w⟩⟩⟩
  all_goals first
    | exact rfl
    | (cases hj : gh14Decode jN with
       | none => simp [gh14ReflC,gh14ReflT,hj,gpwRelO]
       | some j =>
         simpa only [gh14ReflC,gh14ReflT,hj] using gbe14OwnReflT_rel (gh14SearchOf S j) t (.fork kN (.fork φ w)))

theorem gh14InclT_rel (S : Tree) (i : Bool) (t pl : Tree) :
    gpwRelO (gh14InclC S i t pl) (gh14InclT S i t pl) := by
  rcases pl with _ | _ | ⟨jN,_ | _ | ⟨a,_ | _ | ⟨b,φ⟩⟩⟩
  all_goals first
    | exact rfl
    | (cases hj : gh14Decode jN with
       | none => simp [gh14InclC,gh14InclT,hj,gpwRelO]
       | some j =>
         by_cases hg : 2*gpwVal a+2*a.size+φ.size+30≤gpwVal b
         · simp only [gh14InclC,gh14InclT,hj,gpwLL_eq,gh14InclGrade_val,
             hg,ite_true]
           exact ⟨gpwSizeB t,rfl,gpwSizeB_val t⟩
         · simp [gh14InclC,gh14InclT,hj,gpwLL_eq,gh14InclGrade_val,hg,gpwRelO])

mutual
/-- Exact structural mirror, for both actual indices and every certificate. -/
theorem gh14ChkT_rel (S : Tree) (i : Bool) (t : Tree) : gpwRelO (gh14Chk S i t) (gh14ChkT S i t) := by
  have hr := gbe14OwnChkT_rel (gh14SearchOf S i) t
  cases ho : gbe14OwnChk (gh14SearchOf S i) t with
  | none =>
    have he : gbe14OwnChkT (gh14SearchOf S i) t=.leaf := by simpa only [ho,gpwRelO] using hr
    have hd := gh14DispatchT_rel S i t
    rw [gh14Chk.eq_def,ho,gh14ChkT.eq_def,he]
    exact hd
  | some p =>
    obtain ⟨φ,c⟩ := p
    rw [ho] at hr
    obtain ⟨cT,he,hv⟩ := hr
    rw [gh14Chk.eq_def,ho,gh14ChkT.eq_def,he]
    exact ⟨cT,rfl,hv⟩
termination_by (t.size,1)
decreasing_by exact Prod.Lex.right _ (by omega)

theorem gh14DispatchT_rel (S : Tree) (i : Bool) (t : Tree) :
    gpwRelO (gh14DispatchC S i t) (gh14DispatchT S i t) := by
  rw [gh14DispatchT.eq_def]
  cases t with
  | leaf => exact ⟨.stem .leaf,rfl,rfl⟩
  | stem pl =>
    rcases pl with _ | _ | ⟨jN,_ | _ | ⟨kN,p⟩⟩
    all_goals first
      | exact rfl
      | (cases hj : gh14Decode jN with
         | none => simp [gh14DispatchC,hj,gpwRelO]
         | some j =>
           simpa only [gh14DispatchC,hj] using
             gbe14OwnNecT_rel (gh14SearchOf S j) (.stem (.fork jN (.fork kN p))) kN (gh14ChkT_rel S j p))
  | fork tag pl =>
    by_cases hm : tag=.fork .leaf .leaf
    · subst tag
      cases pl with
      | leaf => rfl
      | stem p => rfl
      | fork p q =>
        simpa only [gh14DispatchC,ite_true] using
          gbe14MP_rel (gh14ChkT_rel S i p) (gh14ChkT_rel S i q)
    · by_cases hn : tag=.fork .leaf (Tree.num 1)
      · subst tag
        cases pl with
        | leaf => rfl
        | stem p => rfl
        | fork kN p =>
          simpa only [gh14DispatchC,hm,ite_false,ite_true] using
            gbe14OwnNecT_rel (gh14SearchOf S i) (.fork (.fork .leaf (Tree.num 1)) (.fork kN p)) kN
              (gh14ChkT_rel S i p)
      · by_cases hr : tag=gh14CrossTag
        · subst tag
          simpa only [gh14DispatchC,hm,hn,ite_false,ite_true] using gh14ReflT_rel S (.fork gh14CrossTag pl) pl
        · by_cases hi : tag=gh14InclTag
          · subst tag
            simpa only [gh14DispatchC,hm,hn,hr,ite_false,ite_true] using gh14InclT_rel S i (.fork gh14InclTag pl) pl
          · simp only [gh14DispatchC,hm,hn,hr,hi,ite_false,gpwRelO]
termination_by (t.size,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_all only [Tree.size];omega)
end

theorem gh14ChkT_shape (S : Tree) (i : Bool) (t : Tree) :
    gh14ChkT S i t=.leaf ∨ ∃ φ cT, gh14ChkT S i t=.stem (.fork φ cT) := by
  have h := gh14ChkT_rel S i t
  cases hc : gh14Chk S i t with
  | none => exact Or.inl (by simpa only [hc,gpwRelO] using h)
  | some p =>
    obtain ⟨φ,c⟩ := p
    rw [hc] at h
    obtain ⟨cT,he,hv⟩ := h
    exact Or.inr ⟨φ,cT,he⟩

end Gat
end TreeCalculus

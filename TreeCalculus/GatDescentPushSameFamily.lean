/-
N3 push, workstream A: the accepted same-data migration theorem instantiated
on the original three Boolean patches.

`r15DescMigration_effective` (GatDescent15MigrationDescent) is applied to the
original patches `r15DescPatch`, the coherent nonidentity transitions
`r15DescGoodTransition`, a noninjective symbol map (`r15DescCollapse`), a
nonempty list of source equations, and chart-specific malformed-input raw
fallbacks that really differ. The endpoint operations, a satisfied source
equation and the chart maps are exposed as actual computed values.

The negative control quantifies over every candidate carrier, membership
predicate and family of chart functions into the migrated typed carriers.
One covered typed point and commutation on typed elements already force the
cocycle, so the twisted transitions admit no realization. Dropping coverage
admits the collapsed realization that sends everything to the ill-typed
`none`; that control is compiled below as well.

Scope: this is the selected common fragment. The patches have a single shared
operation (negation), so all three selected symbols denote it. Private
operations and private laws do not occur in this conclusion; full private
presentations are workstream C (`GatDescentPushPrivate`). No execution,
certificate, allocation or runtime cost is asserted.
-/
import TreeCalculus.GatDescent15MigrationExamples

namespace TreeCalculus.Gat

universe u

/-- The three selected common-overlap symbols. The common alphabet is
`Unit`, so the selection is forced; repetitions are permitted. -/
def n3pC : Fin 3 → Unit := fun _ => ()

/-- Nonempty source equations. Under the noninjective `r15DescCollapse`
they become `([0,0],[])`, `([0,2],[2,0])` and `([0,0,2],[2])`. -/
def n3pLaws : List (List (Fin 3) × List (Fin 3)) :=
  [([0, 0], []), ([1, 2], [2, 1]), ([0, 1, 2], [2])]

theorem n3pLaws_nonempty : n3pLaws ≠ [] := by decide

/-- Chart-specific raw fallbacks on malformed inputs. They differ between
chart 1 and the other charts. -/
def n3pJunk (i : Fin 3) : Nat → List (Option Bool) → Option Bool :=
  fun _ _ => if i = 1 then some true else none

/-- The mapped target equations hold in every selected local chart. -/
theorem n3pSelect_laws (i : Fin 3) :
    r15DescHolds (r15DescOverlapSelect r15DescPatch n3pC i)
      (n3pLaws.map (r15DescMapEq r15DescCollapse)) := by
  intro q hq x
  simp only [n3pLaws, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> cases x <;> rfl

/-- The actual migrated global model on the original constructed carrier
(base chart 0). -/
def n3pGlobal : SetModel (Option Bool) :=
  gmSetModel (r15DescGatMigration r15DescCollapse n3pLaws)
    (r15DescToGat (r15DescOverlapGlobal r15DescPatch 0 r15DescGoodTransition n3pC)
      (n3pJunk 0))

/-- The actual migrated chart models on the original chart carriers. -/
def n3pChart (i : Fin 3) : SetModel (Option Bool) :=
  r15DescMigratedOverlap r15DescPatch n3pC n3pJunk r15DescCollapse n3pLaws i

/-- **Workstream A.** The accepted end-to-end theorem, instantiated on the
original patches, coherent nonidentity transitions, nonempty laws and a
noninjective symbol map, with differing raw fallbacks. -/
theorem n3pFamily_effective :
    n3pGlobal.IsModel (r15DescPres n3pLaws) ∧
      (∀ i, (n3pChart i).IsModel (r15DescPres n3pLaws)) ∧
      (∀ i, ggSetIsHom (r15DescPres n3pLaws) n3pGlobal (n3pChart i)
        (Option.map (r15DescGoodTransition 0 i).toFun)) ∧
      (∀ i j, ggSetIsHom (r15DescPres n3pLaws) (n3pChart i) (n3pChart j)
        (Option.map (r15DescGoodTransition i j).toFun)) ∧
      (∀ i j x, Option.map (r15DescGoodTransition i j).toFun
        (Option.map (r15DescGoodTransition 0 i).toFun x) =
          Option.map (r15DescGoodTransition 0 j).toFun x) :=
  r15DescMigration_effective r15DescPatch 0 r15DescGoodTransition r15DescGood_cocycle
    n3pC n3pJunk r15DescCollapse n3pLaws n3pSelect_laws

/-! ## Actual endpoint values -/

/-- The migrated global operations, computed on typed inputs. Symbols 1 and
2 are identified by the collapse; all three denote negation here. -/
theorem n3pGlobal_ops :
    n3pGlobal.op 1 [some true] = some false ∧ n3pGlobal.op 2 [some true] = some false ∧
      n3pGlobal.op 3 [some false] = some true := ⟨rfl, rfl, rfl⟩

/-- The chart map from the global carrier to chart 1 is not the identity. -/
theorem n3pChart_nonidentity :
    Option.map (r15DescGoodTransition 0 1).toFun (some false) = some true := rfl

/-- Typed values agree through the nonidentity transition 0 → 1. -/
theorem n3pChart_typed_values :
    (n3pChart 0).op 1 [some false] = some true ∧
      (n3pChart 1).op 1 [some true] = some false ∧
      Option.map (r15DescGoodTransition 0 1).toFun ((n3pChart 0).op 1 [some false]) =
        (n3pChart 1).op 1 [Option.map (r15DescGoodTransition 0 1).toFun (some false)] :=
  ⟨rfl, rfl, rfl⟩

/-- Raw migrated tables genuinely disagree on a malformed (empty) argument
list, while the typed homomorphisms above still hold. -/
theorem n3pChart_raw_disagree : (n3pChart 0).op 1 [] ≠ (n3pChart 1).op 1 [] := by
  decide

/-- A nonempty source equation holds in the actual migrated global model, by
the accepted axiom derivation and GAT soundness. -/
theorem n3pGlobal_satisfies (q : List (Fin 3) × List (Fin 3)) (hq : q ∈ n3pLaws) :
    n3pGlobal.Holds (.tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort) :=
  SetModel.gat_sound_of_WF (r15DescPres_WF n3pLaws) n3pFamily_effective.1
    (r15DescAx_pres n3pLaws hq)

theorem n3pChart_satisfies (i : Fin 3) (q : List (Fin 3) × List (Fin 3)) (hq : q ∈ n3pLaws) :
    (n3pChart i).Holds
      (.tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort) :=
  SetModel.gat_sound_of_WF (r15DescPres_WF n3pLaws) (n3pFamily_effective.2.1 i)
    (r15DescAx_pres n3pLaws hq)

/-- The third law, evaluated at an actual typed point of the global model. -/
theorem n3pGlobal_law_value :
    n3pGlobal.ev [some true] (r15DescWordTm [0, 1, 2]) = some false ∧
      n3pGlobal.ev [some true] (r15DescWordTm [2]) = some false := ⟨rfl, rfl⟩

/-! ## Covered realizations and the migrated obstruction -/

/-- A covered realization of a transition family on the migrated typed
carriers: a membership predicate on an arbitrary carrier, chart functions,
one covered typed point, and commutation on members. No modelhood or
homomorphism premise is needed for the obstruction below, so it applies in
particular to every GAT realization by homomorphisms. -/
def n3pCovered {Z : Type u} (mem : Z → Prop) (d : Fin 3 → Z → Option Bool)
    (t : ∀ i j : Fin 3, r15DescIso (r15DescRestrict Sum.inl (r15DescPatch i))
      (r15DescRestrict Sum.inl (r15DescPatch j))) : Prop :=
  (∃ z, mem z ∧ d 0 z = some false) ∧
    ∀ i j z, mem z → Option.map (t i j).toFun (d i z) = d j z

/-- The coherent family is realized by the actual migrated global model,
with the original chart maps and a covered typed point. -/
theorem n3pGood_covered :
    n3pCovered (fun z => n3pGlobal.mem 0 [] z)
      (fun i => Option.map (r15DescGoodTransition 0 i).toFun) r15DescGoodTransition :=
  ⟨⟨some false, ⟨rfl, rfl, false, rfl⟩, rfl⟩,
    fun i j z _ => n3pFamily_effective.2.2.2.2 i j z⟩

/-- The twisted transitions are still genuine typed isomorphisms between the
actual migrated chart models. -/
theorem n3pBad_transition_hom (i j : Fin 3) :
    ggSetIsHom (r15DescPres n3pLaws) (n3pChart i) (n3pChart j)
      (Option.map (r15DescBadTransition i j).toFun) :=
  r15DescMigratedOverlap_transition r15DescPatch r15DescBadTransition n3pC n3pJunk
    r15DescCollapse n3pLaws n3pSelect_laws i j

theorem n3pOption_left_inv {O : Type u} {X Y : Type} {A : r15DescAlg O X} {B : r15DescAlg O Y}
    (e : r15DescIso A B) (x : Option X) :
    Option.map e.invFun (Option.map e.toFun x) = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (e.left_inv x)

theorem n3pOption_right_inv {O : Type u} {X Y : Type} {A : r15DescAlg O X} {B : r15DescAlg O Y}
    (e : r15DescIso A B) (y : Option Y) :
    Option.map e.toFun (Option.map e.invFun y) = y := by
  cases y with
  | none => rfl
  | some y => exact congrArg some (e.right_inv y)

/-- **Migrated obstruction.** No carrier, membership predicate and chart
functions realize the twisted transitions with a covered typed point. -/
theorem n3pBad_noRealization {Z : Type u} (mem : Z → Prop) (d : Fin 3 → Z → Option Bool) :
    ¬ n3pCovered mem d r15DescBadTransition := by
  rintro ⟨⟨z, hz, h0⟩, comm⟩
  have h01 := comm 0 1 z hz
  have h12 := comm 1 2 z hz
  have h02 := comm 0 2 z hz
  rw [h0] at h01 h02
  rw [← h01] at h12
  have h := h02.trans h12.symm
  exact absurd h (by decide)

/-- Coverage is necessary: the collapsed realization into the ill-typed
`none` commutes with the twisted transitions on every element. -/
def n3pCollapsed : Fin 3 → Unit → Option Bool := fun _ _ => none

theorem n3pCollapsed_commutes (i j : Fin 3) (z : Unit) :
    Option.map (r15DescBadTransition i j).toFun (n3pCollapsed i z) = n3pCollapsed j z := rfl

theorem n3pCollapsed_uncovered : ¬ ∃ z, n3pCollapsed 0 z = some false := by
  rintro ⟨z, hz⟩
  first
    | cases hz
    | exact Option.noConfusion hz
    | simp [n3pCollapsed] at hz

end TreeCalculus.Gat

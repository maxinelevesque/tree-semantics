/-
# Exact rejection by the installed benchmark

The raw totality theorem allows rejection as a safe outcome. Here a successful
execution on every well-formed argument rules out rejection on that grammar.
Every other token list must fail, with the same path's time and allocation.
-/
import TreeCalculus.ReflHeapPushRaw

set_option autoImplicit false

namespace TreeCalculus.Tree

/-- Resource equality follows from deterministic steps and actual terminal
paths, rather than from separately identified existential resource totals. -/
theorem rhpInstalledExec_halt_unique {c d e : rhpInstalledCfg} {s t a b : Nat}
    (h : rhpInstalledExec c s a d) (g : rhpInstalledExec c t b e)
    (hd : rhpInstalledNext d = none) (he : rhpInstalledNext e = none) :
    d = e ∧ s = t ∧ a = b := by
  have main : ∀ {c d : rhpInstalledCfg} {s a : Nat}, rhpInstalledExec c s a d →
      ∀ {e : rhpInstalledCfg} {t b : Nat}, rhpInstalledExec c t b e →
        rhpInstalledNext d = none → rhpInstalledNext e = none → d = e ∧ s = t ∧ a = b := by
    intro c d s a h
    induction h with
    | refl c =>
      intro e t b g hd he
      cases g with
      | refl => exact ⟨rfl, rfl, rfl⟩
      | cons hs ht =>
        have hn := rhpInstalledStep_next hs
        rw [hd] at hn
        cases hn
    | cons hs ht ih =>
      intro e t b g hd he
      cases g with
      | refl =>
        have hn := rhpInstalledStep_next hs
        rw [he] at hn
        cases hn
      | cons hs' ht' =>
        have eq := Option.some.inj ((rhpInstalledStep_next hs).symm.trans (rhpInstalledStep_next hs'))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        obtain ⟨hend, hsteps, halloc⟩ := ih ht' hd he
        exact ⟨hend, by omega, by omega⟩
  exact main h g hd he

/-- Malformation includes a valid tree outside the fixed argument grammar. -/
def rhpRawArgument (xs : List rhpSourceToken) : Prop :=
  ∃ j s, xs = rhpSourceWire (r15HeapFixedArg j s)

theorem rhpRaw_reject_iff (xs : List rhpSourceToken) :
    (∃ t a, rhpInstalledExec (rhpRawInstalledStart xs) t a .failed) ↔ ¬ rhpRawArgument xs := by
  constructor
  · rintro ⟨t,a,h⟩ ⟨j,s,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := rhpRaw_family_success j s
    have eq := (rhpInstalledExec_halt_unique h hp rfl rfl).1
    cases eq
  · intro bad
    obtain ⟨d,t,a,_,h,_,out,_⟩ := rhpInstalled_raw_total xs
    cases d with
    | failed => exact ⟨t,a,h⟩
    | done D wire H capacity root =>
      obtain ⟨j,s,_,_,_,_,hx,_⟩ := out
      exact (bad ⟨j,s,hx⟩).elim
    | _ => cases out

/-- Every terminal execution has the witnessed resource bounds, including
the failed path. The successful case retains the full readback contract. -/
theorem rhpRaw_exact_resources (xs : List rhpSourceToken) :
    ∃ d t a, ∃ es : r15HeapTrace,
      rhpInstalledExec (rhpRawInstalledStart xs) t a d ∧
      rhpInstalledRunFor t (rhpRawInstalledStart xs) = (a, d) ∧
      rhpRawInstalledOutcome xs d ∧ (d = .failed ↔ ¬ rhpRawArgument xs) ∧
      t ≤ rhpRawInstalledWorkBound xs.length ∧ a ≤ 16 * t ∧
      es.length = t ∧ r15HeapTrace_sum r15HeapEvent.allocated es = a ∧
      r15HeapTrace_valid (rhpRawInstalledInitial xs) es ∧
      r15HeapTrace_peak (rhpRawInstalledInitial xs) es = rhpRawInstalledInitial xs + a ∧
      ∀ e u b, rhpInstalledExec (rhpRawInstalledStart xs) u b e →
        rhpInstalledNext e = none → e = d ∧ u = t ∧ b = a := by
  obtain ⟨d,t,a,es,h,run,out,hb,_,hl,hs,hv,hp⟩ := rhpInstalled_raw_total xs
  have term : rhpInstalledNext d = none := by
    cases d <;> first | rfl | cases out
  refine ⟨d,t,a,es,h,run,out,?_,hb,rhpInstalledExec_allocation h,hl,hs,hv,hp,
    fun _ _ _ g hg => rhpInstalledExec_halt_unique g h hg term⟩
  constructor
  · rintro rfl
    exact (rhpRaw_reject_iff xs).1 ⟨t,a,h⟩
  · intro bad
    obtain ⟨_,_,g⟩ := (rhpRaw_reject_iff xs).2 bad
    exact (rhpInstalledExec_halt_unique h g term rfl).1

end TreeCalculus.Tree

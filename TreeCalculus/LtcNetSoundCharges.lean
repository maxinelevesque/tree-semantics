/-
# Exact strict-source charges for LTC compilation

**`StrictCharges`** refines `StrictEval` with source contractions, copied
and dropped node volumes, and a dispatch surcharge. A rule contributes
two plus its RHS application count to that surcharge. **`StrictEval.charges`**
constructs these counts for every strict derivation. **`StrictCharges.run`**
retains exactly the source strategy as a counted `Ltc.Run`.
All source rules are LTC V5 [disp], `disp-ic.md` §3.1.

Not proved here. These are source counts; identifying them with net pulses
requires an operational simulation. No counts for a different source strategy
are identified with these strict counts.
-/
import TreeCalculus.LtcNetSoundPlan

namespace TreeCalculus.Ltc.Interaction

/-- The explicit structural value of a normal source term [disp]. -/
def treeOf : Tm → Tree
  | .L => .leaf
  | .A (.A .L a) b => .fork (treeOf a) (treeOf b)
  | .A .L a => .stem (treeOf a)
  | _ => .leaf

theorem treeOf_valueTerm (v : Tree) : treeOf (valueTerm v) = v := by
  induction v with
  | leaf => rfl
  | stem a ih => simp only [valueTerm, treeOf, ih]
  | fork a b iha ihb => simp only [valueTerm, treeOf, iha, ihb]

theorem valueTerm_treeOf {v : Tm} (hv : Nf v) : valueTerm (treeOf v) = v := by
  induction hv with
  | leaf => rfl
  | stem ha ih => simp only [treeOf, valueTerm, ih]
  | fork ha hb iha ihb => simp only [treeOf, valueTerm, iha, ihb]

theorem nf_argument {f x : Tm} (h : Nf (.A f x)) : Nf x := by
  cases h with
  | stem hx => exact hx
  | fork _ hx => exact hx

theorem nf_first {a b : Tm} (h : Nf (.A (.A .L a) b)) : Nf a := by
  cases h with
  | fork ha _ => exact ha

/-- Exact source counts and the rule-specific net surcharge [disp]. -/
inductive StrictCharges : Tm → Tm → Nat → Nat → Nat → Nat → Prop where
  | node : StrictCharges .L .L 0 0 0 0
  | stem {f x vx sf cf df qf sx cx dx qx} :
      StrictCharges f .L sf cf df qf → StrictCharges x vx sx cx dx qx →
      StrictCharges (.A f x) (.A .L vx) (sf + sx) (cf + cx) (df + dx) (qf + qx)
  | fork {f x a vx sf cf df qf sx cx dx qx} :
      StrictCharges f (.A .L a) sf cf df qf → StrictCharges x vx sx cx dx qx →
      StrictCharges (.A f x) (.A (.A .L a) vx) (sf + sx) (cf + cx) (df + dx) (qf + qx)
  | contract {f x a b vx rhs v r cr dr sf cf df qf sx cx dx qx sv cv dv qv} :
      StrictCharges f (.A (.A .L a) b) sf cf df qf →
      StrictCharges x vx sx cx dx qx →
      Root (.A (.A (.A .L a) b) vx) rhs r cr dr →
      StrictCharges rhs v sv cv dv qv →
      StrictCharges (.A f x) v (sf + sx + 1 + sv) (cf + cx + cr + cv)
        (df + dx + dr + dv) (qf + qx + (Pattern.netApps r.rhs + 2) + qv)

/-- Forgetting the charges recovers exactly the given strict strategy [disp]. -/
theorem StrictCharges.strict {t v : Tm} {s c d q : Nat} (h : StrictCharges t v s c d q) :
    StrictEval t v := by
  induction h with
  | node => exact .node
  | stem _ _ ihf ihx => exact .stem ihf ihx
  | fork _ _ ihf ihx => exact .fork ihf ihx
  | contract _ _ hr _ ihf ihx ihv => exact .contract ihf ihx hr ihv

/-- Every strict derivation has finite explicit resource and surcharge counts [disp]. -/
theorem StrictEval.charges {t v : Tm} (h : StrictEval t v) :
    ∃ s c d q, StrictCharges t v s c d q := by
  induction h with
  | node => exact ⟨0, 0, 0, 0, .node⟩
  | stem _ _ ihf ihx =>
    obtain ⟨sf, cf, df, qf, hf⟩ := ihf
    obtain ⟨sx, cx, dx, qx, hx⟩ := ihx
    exact ⟨_, _, _, _, .stem hf hx⟩
  | fork _ _ ihf ihx =>
    obtain ⟨sf, cf, df, qf, hf⟩ := ihf
    obtain ⟨sx, cx, dx, qx, hx⟩ := ihx
    exact ⟨_, _, _, _, .fork hf hx⟩
  | contract _ _ hr _ ihf ihx ihv =>
    obtain ⟨sf, cf, df, qf, hf⟩ := ihf
    obtain ⟨sx, cx, dx, qx, hx⟩ := ihx
    obtain ⟨sv, cv, dv, qv, hv⟩ := ihv
    exact ⟨_, _, _, _, .contract hf hx hr hv⟩

private theorem counted_app {f f' x x' : Tm} {sf cf df sx cx dx : Nat}
    (hf : Run f f' sf cf df) (hx : Run x x' sx cx dx) :
    Run (.A f x) (.A f' x') (sf + sx) (cf + cx) (df + dx) := by
  have hl : Run (.A f x) (.A f' x) sf cf df := by
    induction hf with
    | refl => exact .refl _
    | tail _ hs ih => exact .tail ih (.appL _ hs)
  have hr : Run (.A f' x) (.A f' x') sx cx dx := by
    induction hx with
    | refl => exact .refl _
    | tail _ hs ih => exact .tail ih (.appR _ hs)
  exact hl.trans hr

/-- The strict counts are the volumes of an actual contextual source run [disp]. -/
theorem StrictCharges.run {t v : Tm} {s c d q : Nat} (h : StrictCharges t v s c d q) :
    Run t v s c d := by
  induction h with
  | node => exact .refl _
  | stem _ _ ihf ihx => exact counted_app ihf ihx
  | fork _ _ ihf ihx => exact counted_app ihf ihx
  | contract _ _ hr _ ihf ihx ihv =>
    exact (Run.tail (counted_app ihf ihx) (.root hr)).trans ihv

end TreeCalculus.Ltc.Interaction

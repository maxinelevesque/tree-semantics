/-
# A dishonest tree-reflexive object: labels on paths

`TreeCalculus.Theories` asks whether the closed theory of every tree-reflexive
object is the theory of an honest one, in which an element with a shape is the
element built from that shape. The answer is no.

From any tree-reflexive object `R` I build a labelled one. Its elements are pairs
of an element of `R` and a Boolean label at every path. The shape of a labelled
element is that of its underlying element, with the labels below the root
handed to the parts; the root label is forgotten, so an element labelled `true`
at its root has a shape without being built from it. Application is that of
`R` on the underlying elements; the label of a product at a path is computed
by a machine that follows the evaluator's equations, tracing the path back to a
label of an argument or to a node built by the evaluator (label `false`). When
the machine runs forever the label is `true`. The evaluator's equations hold
for the labels because the machine only ever passes a question on, never
combines answers, and because replacing a subexpression by its denotation does
not change a label (`TreeReflexive.LabRel.labOf`).

The machine runs forever on `S I I (S I I)`, whose evaluation unfolds without
end. In the tree-reflexive object `R` of `Tm.sii_easy_model` in which
`S I I (S I I) = △ △`, the labelled `S I I (S I I)` is therefore a stem that is
not `△` applied to anything. By `Tm.closed_honest_iff_values` its closed theory
is not the theory of an honest object, and by `Tm.closed_honest_iff` its term
model has no bottom.

* `TreeReflexive.LabU`, `TreeReflexive.labC`, `TreeReflexive.labD`   labelled elements
* `TreeReflexive.LabEx`, `TreeReflexive.labStep`, `TreeReflexive.labRun`, `TreeReflexive.labOf`
                                        the label machine; `true` when it runs forever
* **`TreeReflexive.LabRel.labOf`**, `TreeReflexive.LabRel.den`   labels are compositional
* **`TreeReflexive.labelled`**          the labelled tree-reflexive object
* `TreeReflexive.labelled_cval_fst`, `TreeReflexive.labelled_kind`,
  `TreeReflexive.labelled_holds_fst`   forgetting labels is a homomorphism keeping shapes
* **`TreeReflexive.labelled_sii_root`**, `TreeReflexive.labelled_sii_dishonest`
                                        `S I I (S I I)` is labelled `true` at its root
* **`Tm.exists_tr_not_honest`**, **`Tm.exists_tr_theory_no_bottom`**
                                        a closed theory of a tree-reflexive object that is not the
                                        theory of an honest one; its term model has no bottom
* `Tm.normT_sii`                        `N (S I I (S I I)) = S I I (S I I)` holds in every bijective
                                        object but not in every object

Not proved here: anything about order or continuity of the labelled object (it
is not presented as a least fixed point of anything); a description of its
closed theory beyond the facts above (I do not know, for example, which closed
terms other than `S I I (S I I)` and the terms built on it are labelled `true`);
and whether every closed theory of a tree-reflexive object arises from an honest
one by labelling.
-/
import TreeCalculus.Forced

namespace TreeCalculus

universe u v

namespace TreeReflexive
open TreeAlgebra

section
variable {U : Type u} (R : TreeReflexive U)

/-! ## Labelled elements -/

/-- Elements of the labelled object: an element of `R` together with a Boolean
label at every path (`false` for the first part of a stem or fork, `true` for
the second part of a fork). -/
def LabU (U : Type u) : Type u := U × (List Bool → Bool)

/-- The structure map: the built element carries the label `false` at its root
and the labels of its parts below. -/
def labC : Shape (LabU U) → LabU U
  | .bot => (R.c .bot, fun _ => false)
  | .leaf => (R.c .leaf, fun _ => false)
  | .stem a => (R.c (.stem a.1), fun p => match p with
      | false :: q => a.2 q
      | _ => false)
  | .fork a b => (R.c (.fork a.1 b.1), fun p => match p with
      | false :: q => a.2 q
      | true :: q => b.2 q
      | [] => false)

/-- The shape of a labelled element: that of its underlying element, with the
labels below the root distributed to the parts. The root label is forgotten. -/
def labD (x : LabU U) : Shape (LabU U) :=
  match R.d x.1 with
  | .bot => .bot
  | .leaf => .leaf
  | .stem u => .stem (u, fun q => x.2 (false :: q))
  | .fork u v => .fork (u, fun q => x.2 (false :: q)) (v, fun q => x.2 (true :: q))

theorem labD_labC (s : Shape (LabU U)) : R.labD (R.labC s) = s := by
  cases s with
  | bot => simp only [labD, labC, R.dc]
  | leaf => simp only [labD, labC, R.dc]
  | stem a => simp only [labD, labC, R.dc]; rfl
  | fork a b => simp only [labD, labC, R.dc]; rfl

/-! ## Expressions and the label machine -/

/-- Expressions over labelled elements: elements, applications, and parts. -/
inductive LabEx (V : Type u) where
  | atom : V → LabEx V
  | app : LabEx V → LabEx V → LabEx V
  | sub : Bool → LabEx V → LabEx V

/-- A part of a shape, `c ⊥` when absent. -/
def child (b : Bool) : Shape U → U
  | .stem u => if b then R.c .bot else u
  | .fork u v => if b then v else u
  | _ => R.c .bot

/-- The underlying value of an expression, computed in `R`. -/
def labVal : LabEx (LabU U) → U
  | .atom a => a.1
  | .app e f => R.app (labVal e) (labVal f)
  | .sub b e => R.child b (R.d (labVal e))

/-- One step of the machine: either the label is known, or it is the label of
another expression at another path. -/
inductive LabStep (V : Type u) where
  | done : Bool → LabStep V
  | next : LabEx V → List Bool → LabStep V

/-- The label of an expression at a path, one step: the evaluator, unfolded once,
following the label rather than the value. -/
def labStep : LabEx (LabU U) → List Bool → LabStep (LabU U)
  | .atom a, p => .done (a.2 p)
  | .sub b e, p => .next e (b :: p)
  | .app e f, p =>
    match R.d (R.labVal e) with
    | .bot => .done false
    | .leaf =>
      match p with
      | false :: q => .next f q
      | _ => .done false
    | .stem _ =>
      match p with
      | [] => .done false
      | false :: q => .next e (false :: q)
      | true :: q => .next f q
    | .fork u _ =>
      match R.d u with
      | .bot => .done false
      | .leaf => .next e (true :: p)
      | .stem _ => .next (.app (.app (.sub false (.sub false e)) f) (.app (.sub true e) f)) p
      | .fork _ _ =>
        match R.d (R.labVal f) with
        | .bot => .done false
        | .leaf => .next e (false :: false :: p)
        | .stem _ => .next (.app (.sub true (.sub false e)) (.sub false f)) p
        | .fork _ _ => .next (.app (.app (.sub true e) (.sub false f)) (.sub true f)) p

/-- The machine run with fuel `n`. -/
def labRun : Nat → LabEx (LabU U) → List Bool → Option Bool
  | 0, _, _ => none
  | n + 1, e, p =>
    match R.labStep e p with
    | .done b => some b
    | .next e' p' => labRun n e' p'

theorem labRun_mono : ∀ (n : Nat) {e : LabEx (LabU U)} {p : List Bool} {b : Bool},
    R.labRun n e p = some b → R.labRun (n + 1) e p = some b
  | 0, _, _, _, h => by cases h
  | n + 1, e, p, b, h => by
    simp only [labRun] at h ⊢
    cases hs : R.labStep e p with
    | done b' => rw [hs] at h; exact h
    | next e' p' => rw [hs] at h; exact labRun_mono n h

theorem labRun_mono' {n m : Nat} (hnm : n ≤ m) {e : LabEx (LabU U)} {p : List Bool} {b : Bool}
    (h : R.labRun n e p = some b) : R.labRun m e p = some b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact R.labRun_mono _ ih

theorem labRun_det {n m : Nat} {e : LabEx (LabU U)} {p : List Bool} {b b' : Bool}
    (h : R.labRun n e p = some b) (h' : R.labRun m e p = some b') : b = b' := by
  have e1 := R.labRun_mono' (Nat.le_max_left n m) h
  have e2 := R.labRun_mono' (Nat.le_max_right n m) h'
  rw [e1] at e2
  exact Option.some.inj e2

open Classical in
/-- The label of an expression at a path: the output of the machine, or `true`
when the machine runs forever. -/
noncomputable def labOf (e : LabEx (LabU U)) (p : List Bool) : Bool :=
  if h : ∃ b n, R.labRun n e p = some b then Classical.choose h else true

theorem labOf_of_run {n : Nat} {e : LabEx (LabU U)} {p : List Bool} {b : Bool}
    (h : R.labRun n e p = some b) : R.labOf e p = b := by
  have hex : ∃ b n, R.labRun n e p = some b := ⟨b, n, h⟩
  rw [labOf, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨m, hm⟩ := Classical.choose_spec hex
  exact R.labRun_det hm h

theorem labOf_of_diverge {e : LabEx (LabU U)} {p : List Bool}
    (h : ∀ n, R.labRun n e p = none) : R.labOf e p = true := by
  have hne : ¬ ∃ b n, R.labRun n e p = some b := by
    rintro ⟨b, n, hn⟩
    rw [h n] at hn
    cases hn
  rw [labOf, dite_eq_right_of_eq_false (eq_false hne)]

theorem labOf_done {e : LabEx (LabU U)} {p : List Bool} {b : Bool}
    (h : R.labStep e p = .done b) : R.labOf e p = b :=
  R.labOf_of_run (n := 1) (by simp only [labRun, h])

theorem labOf_next {e e' : LabEx (LabU U)} {p p' : List Bool}
    (h : R.labStep e p = .next e' p') : R.labOf e p = R.labOf e' p' := by
  by_cases hex : ∃ b n, R.labRun n e' p' = some b
  · obtain ⟨b, n, hn⟩ := hex
    rw [R.labOf_of_run hn]
    exact R.labOf_of_run (n := n + 1) (by simp only [labRun, h]; exact hn)
  · have h1 : ∀ n, R.labRun n e' p' = none := by
      intro n
      cases hn : R.labRun n e' p' with
      | none => rfl
      | some b => exact absurd ⟨b, n, hn⟩ hex
    rw [R.labOf_of_diverge h1]
    apply R.labOf_of_diverge
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [labRun, h]; exact h1 n

/-- The labelled element denoted by an expression. -/
noncomputable def labDen (e : LabEx (LabU U)) : LabU U := (R.labVal e, R.labOf e)

theorem labOf_atom (a : LabU U) (p : List Bool) : R.labOf (.atom a) p = a.2 p :=
  R.labOf_done rfl

theorem labOf_sub (b : Bool) (e : LabEx (LabU U)) (p : List Bool) :
    R.labOf (.sub b e) p = R.labOf e (b :: p) :=
  R.labOf_next rfl

theorem labDen_atom (a : LabU U) : R.labDen (.atom a) = a := by
  show (a.1, R.labOf (.atom a)) = a
  rw [show R.labOf (.atom a) = a.2 from funext (R.labOf_atom a)]
  rfl

/-! ## Compositionality: replacing a subexpression by its denotation -/

/-- `LabRel e e'`: `e'` is `e` with some subexpressions replaced by atoms
carrying their denotations. -/
inductive LabRel : LabEx (LabU U) → LabEx (LabU U) → Prop where
  | atom {e : LabEx (LabU U)} {a : LabU U} : R.labDen e = a → LabRel e (.atom a)
  | self (a : LabU U) : LabRel (.atom a) (.atom a)
  | app {e e' f f'} : LabRel e e' → LabRel f f' → LabRel (.app e f) (.app e' f')
  | sub (b : Bool) {e e'} : LabRel e e' → LabRel (.sub b e) (.sub b e')

theorem LabRel.val {e e' : LabEx (LabU U)} (h : R.LabRel e e') : R.labVal e = R.labVal e' := by
  induction h with
  | atom h => rw [← h]; rfl
  | self => rfl
  | app _ _ ih1 ih2 => simp only [labVal, ih1, ih2]
  | sub b _ ih => simp only [labVal, ih]

/-- Related step results. -/
inductive LabStepRel : LabStep (LabU U) → LabStep (LabU U) → Prop where
  | done (b : Bool) : LabStepRel (.done b) (.done b)
  | next {e e'} (p : List Bool) : R.LabRel e e' → LabStepRel (.next e p) (.next e' p)

theorem labStep_rel {e e' : LabEx (LabU U)} (h : R.LabRel e e') (p : List Bool) :
    (∃ a, e' = .atom a ∧ R.labDen e = a) ∨ R.LabStepRel (R.labStep e p) (R.labStep e' p) := by
  cases h with
  | atom h => exact .inl ⟨_, rfl, h⟩
  | self a => exact .inr (.done _)
  | sub b h => exact .inr (.next _ h)
  | @app e e' f f' h1 h2 =>
    right
    have v1 := LabRel.val R h1
    have v2 := LabRel.val R h2
    simp only [labStep, ← v1, ← v2]
    rcases hd : R.d (R.labVal e) with _ | _ | _ | ⟨u, _⟩ <;> dsimp only
    · exact .done _
    · rcases p with _ | ⟨_ | _, q⟩
      · exact .done _
      · exact .next _ h2
      · exact .done _
    · rcases p with _ | ⟨_ | _, q⟩
      · exact .done _
      · exact .next _ h1
      · exact .next _ h2
    · rcases hu : R.d u with _ | _ | _ | _ <;> dsimp only
      · exact .done _
      · exact .next _ h1
      · exact .next _ (.app (.app (.sub _ (.sub _ h1)) h2) (.app (.sub _ h1) h2))
      · rcases hf : R.d (R.labVal f) with _ | _ | _ | _ <;> dsimp only
        · exact .done _
        · exact .next _ h1
        · exact .next _ (.app (.sub _ (.sub _ h1)) (.sub _ h2))
        · exact .next _ (.app (.app (.sub _ h1) (.sub _ h2)) (.sub _ h2))

theorem labRel_run_left : ∀ (n : Nat) {e e' : LabEx (LabU U)} {p : List Bool} {b : Bool},
    R.LabRel e e' → R.labRun n e p = some b → R.labOf e' p = b
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, e, e', p, b, hr, h => by
    rcases R.labStep_rel hr p with ⟨a, rfl, ha⟩ | hs
    · rw [R.labOf_atom, ← ha]
      exact R.labOf_of_run h
    · simp only [labRun] at h
      generalize hx : R.labStep e p = x at hs h
      generalize hy : R.labStep e' p = y at hs
      cases hs with
      | done b' => cases h; exact R.labOf_done hy
      | next p' hr' => rw [R.labOf_next hy]; exact labRel_run_left n hr' h

theorem labRel_run_right : ∀ (n : Nat) {e e' : LabEx (LabU U)} {p : List Bool} {b : Bool},
    R.LabRel e e' → R.labRun n e' p = some b → R.labOf e p = b
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, e, e', p, b, hr, h => by
    rcases R.labStep_rel hr p with ⟨a, rfl, ha⟩ | hs
    · have e1 : R.labRun (n + 1) (.atom a) p = some (a.2 p) := rfl
      rw [e1] at h
      cases h
      rw [← ha]
      rfl
    · simp only [labRun] at h
      generalize hx : R.labStep e p = x at hs
      generalize hy : R.labStep e' p = y at hs h
      cases hs with
      | done b' => cases h; exact R.labOf_done hx
      | next p' hr' => rw [R.labOf_next hx]; exact labRel_run_right n hr' h

/-- **Compositionality of labels.** -/
theorem LabRel.labOf {e e' : LabEx (LabU U)} (h : R.LabRel e e') (p : List Bool) :
    R.labOf e p = R.labOf e' p := by
  by_cases h1 : ∃ b n, R.labRun n e p = some b
  · obtain ⟨b, n, hn⟩ := h1
    rw [R.labOf_of_run hn, R.labRel_run_left n h hn]
  · by_cases h2 : ∃ b n, R.labRun n e' p = some b
    · obtain ⟨b, n, hn⟩ := h2
      rw [R.labRel_run_right n h hn, R.labOf_of_run hn]
    · have d1 : ∀ n, R.labRun n e p = none := by
        intro n
        cases hn : R.labRun n e p with
        | none => rfl
        | some b => exact absurd ⟨b, n, hn⟩ h1
      have d2 : ∀ n, R.labRun n e' p = none := by
        intro n
        cases hn : R.labRun n e' p with
        | none => rfl
        | some b => exact absurd ⟨b, n, hn⟩ h2
      rw [R.labOf_of_diverge d1, R.labOf_of_diverge d2]

theorem LabRel.den {e e' : LabEx (LabU U)} (h : R.LabRel e e') : R.labDen e = R.labDen e' := by
  show (R.labVal e, R.labOf e) = (R.labVal e', R.labOf e')
  rw [LabRel.val R h, funext (LabRel.labOf R h)]

/-! ## The labelled tree-reflexive object -/

/-- Application of labelled elements: the value in `R`, and the labels computed
by the machine. -/
noncomputable def labApp (a z : LabU U) : LabU U := R.labDen (.app (.atom a) (.atom z))

theorem labDen_sub (b : Bool) (e : LabEx (LabU U)) :
    R.labDen (.sub b e) = (R.child b (R.d (R.labVal e)), fun q => R.labOf e (b :: q)) := by
  show (R.labVal (.sub b e), R.labOf (.sub b e)) = _
  rw [funext (R.labOf_sub b e)]
  rfl

theorem labDen_sub_atom (b : Bool) (a : LabU U) :
    R.labDen (.sub b (.atom a)) = (R.child b (R.d a.1), fun q => a.2 (b :: q)) := by
  rw [labDen_sub]
  simp only [labOf_atom]
  rfl

theorem labDen_sub_sub_atom (b b' : Bool) (a : LabU U) :
    R.labDen (.sub b (.sub b' (.atom a))) =
      (R.child b (R.d (R.child b' (R.d a.1))), fun q => a.2 (b' :: b :: q)) := by
  rw [labDen_sub]
  simp only [labOf_sub, labOf_atom]
  rfl

/-- **The labelled object is tree-reflexive**, with the shape of a labelled
element that of its underlying element. -/
noncomputable def labelled : TreeReflexive (LabU U) where
  c := R.labC
  d := R.labD
  dc := R.labD_labC
  app := R.labApp
  app_eq a z := by
    have hv : (R.labApp a z).1 = R.app a.1 z.1 := rfl
    have he := R.app_eq a.1 z.1
    rcases hda : R.d a.1 with _ | _ | u | ⟨u, v⟩
    · have hd : R.labD a = .bot := by simp only [labD, hda]
      rw [hd]
      apply Prod.ext
      · rw [hv, he, hda]; rfl
      · funext p
        exact R.labOf_done (by simp only [labC, labStep, labVal, hda])
    · have hd : R.labD a = .leaf := by simp only [labD, hda]
      rw [hd]
      apply Prod.ext
      · rw [hv, he, hda]; rfl
      · funext p
        rcases p with _ | ⟨_ | _, q⟩
        · exact R.labOf_done (by simp only [labC, labStep, labVal, hda])
        · exact (R.labOf_next (by simp only [labStep, labVal, hda])).trans (R.labOf_atom z q)
        · exact R.labOf_done (by simp only [labC, labStep, labVal, hda])
    · have hd : R.labD a = .stem (u, fun q => a.2 (false :: q)) := by simp only [labD, hda]
      rw [hd]
      apply Prod.ext
      · rw [hv, he, hda]; rfl
      · funext p
        rcases p with _ | ⟨_ | _, q⟩
        · exact R.labOf_done (by simp only [labC, labStep, labVal, hda])
        · exact (R.labOf_next (by simp only [labStep, labVal, hda])).trans
            (R.labOf_atom a _)
        · exact (R.labOf_next (by simp only [labStep, labVal, hda])).trans (R.labOf_atom z q)
    · have hd : R.labD a = .fork (u, fun q => a.2 (false :: q)) (v, fun q => a.2 (true :: q)) := by
        simp only [labD, hda]
      rw [hd]
      dsimp only
      rcases hdu : R.d u with _ | _ | x | ⟨w, x⟩
      · have hp : R.labD (u, fun q => a.2 (false :: q)) = .bot := by simp only [labD, hdu]
        rw [hp]
        apply Prod.ext
        · rw [hv, he, hda]; simp only [hdu]; rfl
        · funext p
          exact R.labOf_done (by simp only [labC, labStep, labVal, hda, hdu])
      · have hp : R.labD (u, fun q => a.2 (false :: q)) = .leaf := by simp only [labD, hdu]
        rw [hp]
        apply Prod.ext
        · rw [hv, he, hda]; simp only [hdu]
        · funext p
          exact (R.labOf_next (by simp only [labStep, labVal, hda, hdu])).trans
            (R.labOf_atom a _)
      · have hp : R.labD (u, fun q => a.2 (false :: q))
            = .stem (x, fun q => a.2 (false :: false :: q)) := by simp only [labD, hdu]
        rw [hp]
        apply Prod.ext
        · rw [hv, he, hda]; simp only [hdu]; rfl
        · funext p
          show R.labOf (.app (.atom a) (.atom z)) p = _
          rw [R.labOf_next (e' := .app (.app (.sub false (.sub false (.atom a))) (.atom z))
            (.app (.sub true (.atom a)) (.atom z))) (p' := p)
            (by simp only [labStep, labVal, hda, hdu])]
          apply LabRel.labOf
          refine .app (.atom (LabRel.den R (.app (.atom ?_) (.self _))))
            (.atom (LabRel.den R (.app (.atom ?_) (.self _))))
          · rw [labDen_sub_sub_atom, hda]; simp only [child, Bool.false_eq_true, ↓reduceIte, hdu]; rfl
          · rw [labDen_sub_atom, hda]; rfl
      · have hp : R.labD (u, fun q => a.2 (false :: q))
            = .fork (w, fun q => a.2 (false :: false :: q))
                (x, fun q => a.2 (false :: true :: q)) := by simp only [labD, hdu]
        rw [hp]
        dsimp only
        rcases hdz : R.d z.1 with _ | _ | u' | ⟨u', v'⟩
        · have hz : R.labD z = .bot := by simp only [labD, hdz]
          rw [hz]
          apply Prod.ext
          · rw [hv, he, hda]; simp only [hdu, hdz]; rfl
          · funext p
            exact R.labOf_done (by simp only [labC, labStep, labVal, hda, hdu, hdz])
        · have hz : R.labD z = .leaf := by simp only [labD, hdz]
          rw [hz]
          apply Prod.ext
          · rw [hv, he, hda]; simp only [hdu, hdz]
          · funext p
            exact (R.labOf_next (by simp only [labStep, labVal, hda, hdu, hdz])).trans
              (R.labOf_atom a _)
        · have hz : R.labD z = .stem (u', fun q => z.2 (false :: q)) := by
            simp only [labD, hdz]
          rw [hz]
          apply Prod.ext
          · rw [hv, he, hda]; simp only [hdu, hdz]; rfl
          · funext p
            show R.labOf (.app (.atom a) (.atom z)) p = _
            rw [R.labOf_next (e' := .app (.sub true (.sub false (.atom a))) (.sub false (.atom z)))
              (p' := p) (by simp only [labStep, labVal, hda, hdu, hdz])]
            apply LabRel.labOf
            refine .app (.atom ?_) (.atom ?_)
            · rw [labDen_sub_sub_atom, hda]; simp only [child, Bool.false_eq_true, ↓reduceIte, hdu]; rfl
            · rw [labDen_sub_atom, hdz]; rfl
        · have hz : R.labD z = .fork (u', fun q => z.2 (false :: q))
              (v', fun q => z.2 (true :: q)) := by
            simp only [labD, hdz]
          rw [hz]
          apply Prod.ext
          · rw [hv, he, hda]; simp only [hdu, hdz]; rfl
          · funext p
            show R.labOf (.app (.atom a) (.atom z)) p = _
            rw [R.labOf_next (e' := .app (.app (.sub true (.atom a)) (.sub false (.atom z)))
              (.sub true (.atom z))) (p' := p) (by simp only [labStep, labVal, hda, hdu, hdz])]
            apply LabRel.labOf
            refine .app (.atom (LabRel.den R (.app (.atom ?_) (.atom ?_)))) (.atom ?_)
            · rw [labDen_sub_atom, hda]; rfl
            · rw [labDen_sub_atom, hdz]; rfl
            · rw [labDen_sub_atom, hdz]; rfl

/-! ## Properties of the labelled object -/

open scoped Tm

theorem labelled_c (s : Shape (LabU U)) : R.labelled.c s = R.labC s := rfl

/-- Forgetting labels commutes with interpretation. -/
theorem labelled_interp_fst {α : Type v} (ρ : α → R.labelled.Carrier) :
    ∀ t : Tm α, (Tm.interp ρ t).1 = Tm.interp (A := R.Carrier) (fun x => (ρ x).1) t
  | .L => rfl
  | .V _ => rfl
  | .A f a => by
    show R.app (Tm.interp ρ f).1 (Tm.interp ρ a).1 = _
    rw [labelled_interp_fst ρ f, labelled_interp_fst ρ a]
    rfl

theorem labelled_cval_fst (t : Tm Empty) :
    (Tm.cval R.labelled.Carrier t).1 = Tm.cval R.Carrier t := by
  show (Tm.interp (nofun : Empty → R.labelled.Carrier) t).1 = Tm.interp (A := R.Carrier) nofun t
  rw [labelled_interp_fst]
  exact congrArg (fun r => Tm.interp (A := R.Carrier) r t) (funext nofun)

/-- A labelled element has the shape kind of its underlying element. -/
theorem labelled_kind (a : R.labelled.Carrier) :
    (R.labelled.dC a).kind = (R.dC a.1).kind := by
  show (R.labD a).kind = (R.d a.1).kind
  unfold labD
  cases R.d a.1 <;> rfl

/-- The labelled object has the same closed theory as `R` on equations whose
sides have different underlying values: forgetting labels is a homomorphism. -/
theorem labelled_holds_fst {t s : Tm Empty} (h : Tm.Holds R.labelled.Carrier t s) :
    Tm.Holds R.Carrier t s := by
  intro ρ
  rw [show ρ = nofun from funext nofun]
  show Tm.cval R.Carrier t = Tm.cval R.Carrier s
  rw [← R.labelled_cval_fst t, ← R.labelled_cval_fst s]
  exact congrArg Prod.fst (h nofun)

/-- Built elements carry the label `false` at the root. -/
theorem labC_root (s : Shape (LabU U)) : (R.labC s).2 [] = false := by
  cases s <;> rfl

/-- **The labelled `S I I (S I I)` carries the label `true` at its root**: the
label machine follows the evaluator's unfolding of the self-application, which
never stops. -/
theorem labelled_sii_root :
    (Tm.cval R.labelled.Carrier (Tm.siiT ∙ Tm.siiT)).2 [] = true := by
  let S : U := Tm.cval R.Carrier Tm.siiT
  let I0 : R.Carrier := I
  have hS : R.d S = .fork (R.c (.stem I0)) I0 := by
    show R.dC (△ ⬝ (△ ⬝ I0) ⬝ I0) = _
    rw [R.fork_eq, R.dcC, R.stem_eq]; rfl
  have hI : R.app I0 S = S := I_app (A := R.Carrier) S
  -- the invariant: an application of two expressions both worth `S`, at the root
  have inv : ∀ n (e1 e2 : LabEx (LabU U)), R.labVal e1 = S → R.labVal e2 = S →
      R.labRun n (.app e1 e2) [] = none := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro e1 e2 h1 h2
      have hstep : R.labStep (.app e1 e2) [] =
          .next (.app (.app (.sub false (.sub false e1)) e2) (.app (.sub true e1) e2)) [] := by
        simp only [labStep, h1, hS, R.dc]
      simp only [labRun, hstep]
      apply ih
      · show R.app (R.child false (R.d (R.child false (R.d (R.labVal e1))))) (R.labVal e2) = S
        rw [h1, h2, hS]
        simp only [child, Bool.false_eq_true, ↓reduceIte, R.dc]
        exact hI
      · show R.app (R.child true (R.d (R.labVal e1))) (R.labVal e2) = S
        rw [h1, h2, hS]
        simp only [child, ↓reduceIte]
        exact hI
  show R.labOf (.app (.atom (Tm.cval R.labelled.Carrier Tm.siiT))
    (.atom (Tm.cval R.labelled.Carrier Tm.siiT))) [] = true
  exact R.labOf_of_diverge (fun n => inv n _ _ (R.labelled_cval_fst _) (R.labelled_cval_fst _))

/-- **If `S I I (S I I)` has a shape in `R`, its labelled value has that shape
without being built from it.** -/
theorem labelled_sii_dishonest (h : R.d (Tm.cval R.Carrier (Tm.siiT ∙ Tm.siiT)) ≠ .bot) :
    R.labelled.dC (Tm.cval R.labelled.Carrier (Tm.siiT ∙ Tm.siiT)) ≠ .bot ∧
      R.labelled.cC (R.labelled.dC (Tm.cval R.labelled.Carrier (Tm.siiT ∙ Tm.siiT)))
        ≠ Tm.cval R.labelled.Carrier (Tm.siiT ∙ Tm.siiT) := by
  constructor
  · intro e
    apply h
    have := R.labelled_kind (Tm.cval R.labelled.Carrier (Tm.siiT ∙ Tm.siiT))
    rw [e, labelled_cval_fst] at this
    exact Shape.kind_eq_none.mp this.symm
  · intro e
    have e2 := congrArg (fun x : LabU U => x.2 []) e
    rw [R.labelled_sii_root] at e2
    have e3 : (R.labC (R.labelled.dC (Tm.cval R.labelled.Carrier (Tm.siiT ∙ Tm.siiT)))).2 []
        = false := R.labC_root _
    exact Bool.false_ne_true (e3.symm.trans e2)

end

end TreeReflexive

namespace Tm
open TreeAlgebra

/-- The tree-reflexive object of `S I I (S I I) = △ △`, with labels. -/
theorem exists_sii_dishonest :
    ∃ R : TreeReflexive (TreeReflexive.LabU Lazy),
      R.dC (cval R.Carrier (siiT ∙ siiT)) ≠ .bot ∧
        R.cC (R.dC (cval R.Carrier (siiT ∙ siiT))) ≠ cval R.Carrier (siiT ∙ siiT) := by
  obtain ⟨R, _, hR⟩ := sii_easy_model (L ∙ L)
  refine ⟨R.labelled, R.labelled_sii_dishonest ?_⟩
  have e : cval R.Carrier (siiT ∙ siiT) = cval R.Carrier (L ∙ L) := hR nofun
  rw [show R.d (cval R.Carrier (siiT ∙ siiT)) = R.dC (cval R.Carrier (siiT ∙ siiT)) from rfl, e]
  exact dC_ne_bot_of_hnf R (.inr (.inl ⟨L, .refl _⟩))

/-- **Not every closed theory of a tree-reflexive object is the theory of an
honest one.** -/
theorem exists_tr_not_honest :
    ∃ (U : Type) (R : TreeReflexive U), ¬ ∃ (U0 : Type) (R0 : TreeReflexive U0), R0.Honest ∧
      ∀ t s : Tm Empty, Holds R0.Carrier t s ↔ Holds R.Carrier t s := by
  obtain ⟨R, h1, h2⟩ := exists_sii_dishonest
  exact ⟨TreeReflexive.LabU Lazy, R, fun h => h2 ((closed_honest_iff_values R).mp h _ h1)⟩

/-- Equivalently: a closed theory of a tree-reflexive object whose term model has
no bottom. By `Tm.closed_tr_iff` the term model still carries a tree-reflexive
structure with its own leaf and application; by `Tm.closed_honest_iff` no such
structure is honest. -/
theorem exists_tr_theory_no_bottom :
    ∃ T : Theory Empty, (∃ (U : Type) (R : TreeReflexive U), ∀ t s, T.rel t s ↔ Holds R.Carrier t s)
      ∧ ¬ ∃ b : T.Model, IsBottom b := by
  obtain ⟨U, R, hR⟩ := exists_tr_not_honest
  refine ⟨thy R.Carrier, ⟨U, R, fun _ _ => Iff.rfl⟩, fun hb => hR ?_⟩
  obtain ⟨U0, R0, h0, h⟩ := (closed_honest_iff (thy R.Carrier)).mpr hb
  exact ⟨U0, R0, h0, fun t s => (h t s).symm⟩

/-- `N (S I I (S I I)) = S I I (S I I)` holds in every tree-reflexive object with
bijective structure map, but not in every tree-reflexive object: the bijective
objects are not complete for `TRth`. -/
theorem normT_sii :
    (∀ (U : Type) (R : TreeReflexive U), Function.Surjective R.c →
        Holds R.Carrier (normT ∙ (siiT ∙ siiT) : Tm Empty) (siiT ∙ siiT))
      ∧ ¬ trTheory.rel (normT ∙ (siiT ∙ siiT)) (siiT ∙ siiT) := by
  refine ⟨fun U R hs => holds_normT_surjective R hs _, fun h => ?_⟩
  obtain ⟨R, _, h2⟩ := exists_sii_dishonest
  apply h2
  have e : TreeAlgebra.triage △ △ △ ⬝ cval R.Carrier (siiT ∙ siiT)
      = cval R.Carrier (siiT ∙ siiT) := h _ R nofun
  rw [cval_normT_app] at e
  exact e

end Tm

end TreeCalculus

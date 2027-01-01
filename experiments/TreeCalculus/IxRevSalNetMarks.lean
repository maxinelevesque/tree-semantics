/-
Track the occurrence produced by the last interaction in the two inverse
peaks. The comparison changes labels in the outputs and uses only
equivalence. No interaction fires on the marked graphs. The terminal
control also relabels the cap's new nullary e as b.

At the ordinary labels these are the original contributions. At the test
labels, k marks the new f and l marks the f already in the argument. The
new and old cells have identical arity. The wire invariant can tell which
one is attached to the nullary e. An optional closed f(e) on the interface
tests stability under that addition. In the single-rule example no
additive total of natural-number weights by kind separates the outputs.
-/
import TreeCalculus.IxRevSalNetCells
import TreeCalculus.IxRevSalCount

namespace TreeCalculus.Ix.Rev.Sal.Net

/-- A single representative exposes both whole contributions in disjoint
list positions. Undoing either block must present the specified arm.
Names, ordering and wire subdivisions in all three given endpoints are free
to differ up to Equivalent. The witness specifies the candidate predecessor
equations p.equation :: q.equation :: rest. Its WF and four steps are derived.
This condition is about endpoints, not the identity of a given pair of runs. -/
def Separate (T : List (Rule S)) (L R D : Configuration S) : Prop :=
  ∃ r s : Rule S, (∃ a ∈ T, a.Renaming r) ∧ (∃ b ∈ T, b.Renaming s) ∧
    r.WF ∧ s.WF ∧ ∃ p : Instance r, ∃ q : Instance s,
    p.Fresh ∧ q.Fresh ∧
    ∃ I rest, Equivalent L ⟨I, p.equation :: (q.contribution ++ rest)⟩ ∧
      Equivalent R ⟨I, q.equation :: (p.contribution ++ rest)⟩ ∧
      Equivalent D ⟨I, p.contribution ++ (q.contribution ++ rest)⟩

/-- Joint exposure suffices for a square on the original net classes. -/
theorem Separate.square {T : List (Rule S)} {L R D : Configuration S}
    (h : Separate T L R D) (hl : L.WF) (hr : R.WF) (hd : D.WF) :
    (∃ P, Step T P (of L hl) ∧ Step T P (of R hr)) ∧
      Step T (of L hl) (of D hd) ∧ Step T (of R hr) (of D hd) := by
  obtain ⟨r,s,ar,as',rw',sw,p,q,fp,fq,I,rest,el,er,ed⟩ := h
  have a := el.wf_iff.mp hl
  have b := er.wf_iff.mp hr
  have c := ed.wf_iff.mp hd
  have hp := separate_predecessor_wf rw' sw p q I rest a b c
  obtain ⟨pl,pr,ld,rd⟩ := separate_contribution_diamond ar as' rw' sw p q fp fq I rest hp a b c
  rw [(of_eq_iff hl a).mpr el, (of_eq_iff hr b).mpr er, (of_eq_iff hd c).mpr ed]
  exact ⟨⟨of _ hp,step_of_interaction hp a pl,step_of_interaction hp b pr⟩,
    step_of_interaction a c ld, step_of_interaction b c rd⟩

namespace Overlap.Marks
open Square
set_option maxHeartbeats 3000000

theorem cap_stem_not_separate : ¬ Separate table sourceR sourceS target := by
  intro h
  obtain ⟨⟨P, hp, _⟩, _⟩ := h.square sourceR_wf sourceS_wf target_wf
  exact no_incoming.1 P hp

abbrev U := Term signature.Kind
abbrev C := Configuration signature
def cell (j : Kind) (u : U) : U := .agent j [u]
def extra (pad : Bool) : List U := if pad then [sprout ground] else []

-- The cap and stem emit on interface wire 10. The square instead has
-- a surviving f inside an actual argument and a new f in the rule pattern.
def cap (j : Kind) (pad : Bool) : C :=
  ⟨.name 10 :: extra pad, [Equation.mk (.name 10) (cell j ground)]⟩
def stem (j : Kind) (pad : Bool) : C :=
  ⟨.name 10 :: extra pad, [Equation.mk (.name 10) (cell j (.name 0)), Equation.mk ground (.name 0)]⟩
def tip (j : Kind) (pad : Bool) : C := ⟨cell j ground :: extra pad, []⟩
def out (old new : Kind) (b pad : Bool) : C :=
  ⟨.name 5 :: extra pad, [Equation.mk (cell old (arg b)) (cell new (.name 0)),
    Equation.mk (arg (!b)) (.name 0)]⟩
def resolved (old new : Kind) (b pad : Bool) : C :=
  ⟨.name 5 :: extra pad, [Equation.mk (cell old (arg b)) (cell new (arg (!b)))]⟩

theorem originals (b : Bool) :
    cap .f false = resultR ∧ stem .f false = resultS ∧ tip .f false = target ∧
    out .f .f b false = emitted b ∧ resolved .f .f b false = bottom ∧
    resultR.equations = pairR.contribution ∧ resultS.equations = pairS.contribution ∧
    (emitted b).equations = (pair b).contribution := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  cases b
  · unfold resolved bottom cfg
    rw [Equation.mk_comm]
    rfl
  · rfl

private theorem names (j : Kind) (a : U) : (cell j a).names = a.names :=
  (Term.names_agent (K := signature.Kind) j [a]).trans (by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil])
private theorem cn (a b : U) (n : Nat) :
    (Equation.mk a b).count n = a.names.count n + b.names.count n := rfl
private theorem ew (a b : U) :
    Equation.WF signature (Equation.mk a b) ↔ a.WF signature ∧ b.WF signature := Iff.rfl
private theorem cw {j : Kind} (hj : signature.arity j = 1) {a : U} (ha : a.WF signature) :
    (cell j a).WF signature := unary_wf j hj a ha
private theorem gw : (sprout ground).WF signature := unary_wf .f rfl _ ground_wf

private theorem valid {i j : Kind} (hi : signature.arity i = 1) (hj : signature.arity j = 1)
    (b pad : Bool) :
    (cap j pad).WF ∧ (stem j pad).WF ∧ (tip j pad).WF ∧
    (out i j b pad).WF ∧ (resolved i j b pad).WF := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    refine ⟨?_,?_,?_⟩
    · cases pad <;> simp [cap,stem,tip,out,resolved,extra,gw,cw hj ground_wf]
    · cases b <;> simp [cap,stem,tip,out,resolved,ew,arg,ground_wf,cw hi,cw hj]
    · intro n
      cases pad <;> cases b <;> by_cases hn : 0 = n <;> by_cases h5 : 5 = n <;>
        by_cases h10 : 10 = n <;>
        simp [cap,stem,tip,out,resolved,extra,arg,cn,names,sprout_names,ground_names,
          Term.names,hn,h5,h10] <;> omega

private theorem sc (x : Nat) (u : U) (j : Kind) (a : U) :
    Term.subst x u (cell j a) = cell j (Term.subst x u a) :=
  Term.subst_agent (K := signature.Kind) x u j [a]
private theorem sg (x : Nat) (u : U) : Term.subst x u ground = ground :=
  Term.subst_agent (K := signature.Kind) x u .e []
private theorem sx (x : Nat) (u : U) (pad : Bool) :
    (extra pad).map (Term.subst x u) = extra pad := by
  cases pad
  · rfl
  · change [Term.subst x u (cell .f ground)] = [cell .f ground]
    rw [sc,sg]

theorem cap_wires (j : Kind) (hj : signature.arity j = 1) (pad : Bool) :
    Indirection (stem j pad) (cap j pad) ∧ Indirection (cap j pad) (tip j pad) := by
  obtain ⟨hc,hs,ht,_⟩ := valid hj hj true pad
  constructor
  · refine ⟨0,ground,[Equation.mk (.name 10) (cell j (.name 0))],
      by simp [ground_names],.inr ⟨_,List.mem_cons_self,?_⟩,hs,hc,?_,?_,?_⟩
    · simp [names,Term.names]
    · rw [Equation.mk_comm (.name 0) ground]
      exact List.Perm.swap _ _ []
    · simp [cap,stem,sx,Term.subst]
    · simp [cap,sc,Term.subst]
  · refine ⟨10,cell j ground,[],by simp [names,ground_names],
      .inl (by simp [cap,Term.names]),hc,ht,.refl _,?_,.refl _⟩
    simp [tip,cap,sx,Term.subst]

theorem square_wire (i j : Kind) (hi : signature.arity i = 1) (hj : signature.arity j = 1)
    (b pad : Bool) : Indirection (out i j b pad) (resolved i j b pad) := by
  obtain ⟨_,_,_,he,hd⟩ := valid hi hj b pad
  refine ⟨0,arg (!b),[Equation.mk (cell i (arg b)) (cell j (.name 0))],
    by cases b <;> simp [arg,ground_names,Term.names],.inr ⟨_,List.mem_cons_self,?_⟩,
    he,hd,?_,?_,?_⟩
  · simp [names,Term.names]
  · rw [Equation.mk_comm (.name 0) (arg (!b))]
    exact List.Perm.swap _ _ []
  · simp [resolved,out,sx,Term.subst]
  · cases b <;> simp [resolved,sc,sg,arg,Term.subst]

/-- The two tagged outputs of the square cannot coincide, even after
arbitrary further alpha and indirection changes on either side. -/
theorem square_marks (pad : Bool) {a b : C}
    (ha : Equivalent (out .l .k true pad) a)
    (hb : Equivalent (out .l .k false pad) b) : ¬ Equivalent a b := by
  intro h
  have path : Equivalent (resolved .l .k false pad) (resolved .l .k true pad) :=
    .trans (.symm (.indirection (square_wire .l .k rfl rfl false pad)))
      (.trans hb (.trans (.symm h) (.trans (.symm ha)
        (.indirection (square_wire .l .k rfl rfl true pad)))))
  have ok : Wire.Soluble (resolved .l .k false pad) := by
    refine ⟨fun _ => true, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change Wire.value (fun _ => true) (.agent .l [.name 5]) =
      Wire.value (fun _ => true) (.agent .k [ground])
    simp [Wire.value]
  obtain ⟨ρ,hρ⟩ := (Wire.soluble_iff path).mp ok
  have bad := hρ _ List.mem_cons_self
  change Wire.value ρ (.agent .l [.agent .e []]) = Wire.value ρ (.agent .k [.name 5]) at bad
  simp [Wire.value] at bad

theorem cap_marks (pad : Bool) {a b : C}
    (ha : Equivalent (cap .k pad) a) (hb : Equivalent (stem .k pad) b) :
    Equivalent a b := by
  exact .trans (.symm ha) (.trans (.symm (.indirection (cap_wires .k rfl pad).1)) hb)

/-- On forgetting the colours the outputs coincide on both sides,
including with the extra closed interface term. -/
theorem plain_outputs (pad : Bool) :
    Equivalent (cap .f pad) (stem .f pad) ∧
    Equivalent (out .f .f true pad) (out .f .f false pad) := by
  have flip : resolved .f .f true pad = resolved .f .f false pad := by
    unfold resolved
    rw [Equation.mk_comm]
    rfl
  have a := square_wire .f .f rfl rfl true pad
  rw [flip] at a
  exact ⟨.symm (.indirection (cap_wires .f rfl pad).1),
    .trans (.indirection a) (.symm (.indirection (square_wire .f .f rfl rfl false pad)))⟩

/-- Weighting the labels in any way cannot reproduce the wire observation,
even on representatives chosen independently after marking. -/
theorem marks_same_counts (w : signature.Kind → Nat) (pad : Bool) {a b : C}
    (ha : Equivalent (out .l .k true pad) a)
    (hb : Equivalent (out .l .k false pad) b) :
    Cells.total w a = Cells.total w b := by
  rw [← Cells.invariant w ha, ← Cells.invariant w hb]
  have mark (j : Kind) (t : U) :
      Cells.term w (cell j t) = w j + (Cells.term w t + 0) := by
    have h : Cells.term w (cell j t) = w j + ([t].map (Cells.term w)).sum :=
      Cells.term.eq_2 w j [t]
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] using h
  simp only [Cells.total, out, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Cells.eqn_mk, mark, arg, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Also mark the terminal cell created by the cap. The stem does not
produce that cell, so its original e remains unchanged. -/
def capTerminal (z : Kind) : C :=
  ⟨[.name 10], [Equation.mk (.name 10) (cell .k (.agent z []))]⟩

theorem cap_full_marks :
    capTerminal .e = cap .k false ∧ (capTerminal .b).WF ∧
    ¬ Equivalent (capTerminal .b) (stem .k false) := by
  have bw : (Term.agent (K := signature.Kind) .b []).WF signature :=
    (Term.wf_agent ..).mpr ⟨rfl, by simp⟩
  have bn : (Term.agent (K := signature.Kind) .b []).names = [] :=
    Term.names_agent (K := signature.Kind) .b []
  refine ⟨rfl,⟨by simp [capTerminal],?_,?_⟩,?_⟩
  · simp [capTerminal,ew,cw (j := .k) rfl bw]
  · intro n
    by_cases h : 10 = n <;>
      simp [capTerminal,cn,names,bn,Term.names,h]
  · intro h
    have path : Equivalent (capTerminal .b) (cap .k false) :=
      .trans h (.indirection (cap_wires .k rfl false).1)
    have ht := Cells.invariant (fun j => if (j : Kind) = .b then 1 else 0) path
    have ct (w : Kind → Nat) (j : Kind) (ts : List (Term Kind)) :
        Cells.term w (.agent j ts) = w j + (ts.map (Cells.term w)).sum :=
      Cells.term.eq_2 w j ts
    simp only [Cells.total,capTerminal,cap,extra,cell,ground,Cells.eqn_mk,Cells.term.eq_1,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Bool.false_eq_true,↓reduceIte] at ht
    repeat' first | erw [ct] at ht | erw [List.map_cons] at ht | erw [List.map_nil] at ht |
      erw [List.sum_cons] at ht | erw [List.sum_nil] at ht
    revert ht
    decide +kernel

-- Undo both contributions on one subdivision. Wire 7 joins the two
-- occurrences. The fresh internal wires 0 and 1 must be different here.
private def x (b : Bool) : Nat := if b then 0 else 1
private def slot (b : Bool) : Instance (stemRule (x b)) := ⟨[.name 7, arg b],rfl⟩
private def mixed (b : Bool) : C :=
  cfg [active (.name 7) (arg (!b)), Equation.mk (.name 7) (sprout (.name (x b))),
       Equation.mk (arg b) (.name (x b))]
private def joined : C :=
  cfg [Equation.mk (.name 7) (sprout (.name 1)), Equation.mk (.name 5) (.name 1),
       Equation.mk (.name 7) (sprout (.name 0)), Equation.mk ground (.name 0)]
private def middle : C :=
  cfg [Equation.mk (.name 5) (.name 1), Equation.mk (sprout (.name 1)) (sprout (.name 0)),
       Equation.mk ground (.name 0)]

private theorem an (a b : U) (n : Nat) :
    (active a b).count n = a.names.count n + b.names.count n := by
  change (cell .k a).names.count n + (cell .l b).names.count n = _
  rw [names,names]

private theorem aw {a b : U} (ha : a.WF signature) (hb : b.WF signature) :
    Equation.WF signature (active a b) :=
  ⟨unary_wf .k rfl _ ha,unary_wf .l rfl _ hb⟩

private theorem fw {a : U} (ha : a.WF signature) : (sprout a).WF signature :=
  unary_wf .f rfl _ ha

private theorem configs (b : Bool) :
    (mixed b).WF ∧ (wired b).WF ∧ (arm b).WF ∧ joined.WF ∧ middle.WF := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    refine ⟨by simp [mixed,wired,arm,joined,middle,cfg],?_,?_⟩
    · cases b <;> simp [mixed,wired,arm,joined,middle,cfg,ew,aw,fw,ground_wf,arg]
    · intro n
      cases b <;> by_cases a : 0 = n <;> by_cases c : 1 = n <;>
        by_cases d : 5 = n <;> by_cases e : 7 = n <;>
        simp [mixed,wired,arm,joined,middle,cfg,arg,x,cn,an,sprout_names,ground_names,
          Term.names,a,c,d,e] <;> omega

private theorem ss (n : Nat) (u a : U) :
    Term.subst n u (sprout a) = sprout (Term.subst n u a) := sc n u .f a
private theorem sa (n : Nat) (u a b : U) :
    Equation.subst n u (active a b) = active (Term.subst n u a) (Term.subst n u b) := by
  change Equation.mk (Term.subst n u (cell .k a)) (Term.subst n u (cell .l b)) = _
  rw [sc,sc]
  rfl

private theorem unmixed (b : Bool) : Equivalent (arm b) (mixed b) := by
  obtain ⟨hm,hw,ha,_⟩ := configs b
  have w : Indirection (mixed b) (wired b) := by
    refine ⟨x b,arg b,[Equation.mk (.name 7) (sprout (.name (x b))),active (.name 7) (arg (!b))],
      by cases b <;> simp [arg,x,ground_names,Term.names],.inr ⟨_,List.mem_cons_self,?_⟩,
      hm,hw,?_,?_,?_⟩
    · simp [sprout_names,Term.names]
    · rw [Equation.mk_comm (.name (x b)) (arg b)]
      exact (List.Perm.swap _ _ _).trans
        ((List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _))
    · cases b <;> simp [mixed,wired,cfg,x,Term.subst]
    · cases b <;> simp [wired,cfg,x,sa,ss,sg,arg,Term.subst]
  have j : Indirection (wired b) (arm b) := by
    refine ⟨7,sprout (arg b),[active (.name 7) (arg (!b))],
      by cases b <;> simp [arg,sprout_names,ground_names,Term.names],
      .inr ⟨_,List.mem_cons_self,?_⟩,hw,ha,.refl _,?_,?_⟩
    · simp [Equation.occurs_iff_count_pos,an,Term.names]
      omega
    · simp [arm,wired,cfg,Term.subst]
    · cases b <;> simp [arm,cfg,sa,sg,arg,Term.subst]
  exact .symm (.trans (.indirection w) (.indirection j))

private theorem unjoined : Equivalent bottom joined := by
  obtain ⟨_,_,_,hj,hm⟩ := configs false
  have first : Indirection joined middle := by
    refine ⟨7,sprout (.name 1),[Equation.mk (.name 5) (.name 1),
      Equation.mk (.name 7) (sprout (.name 0)), Equation.mk ground (.name 0)],
      by simp [sprout_names,Term.names],.inr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩,
      hj,hm,.refl _,?_,?_⟩
    · simp [Term.names]
    · simp [middle,joined,cfg,Term.subst]
    · simp [middle,cfg,ss,sg,Term.subst]
  have last := (to_bottom false).2
  have he : (emitted false).WF := by
    obtain ⟨_,_,_,_,_,h,_⟩ := last
    exact h
  have second : Indirection middle (emitted false) := by
    refine ⟨1,.name 5,[Equation.mk (sprout (.name 1)) (sprout (.name 0)),
      Equation.mk ground (.name 0)],by simp [Term.names],.inr ⟨_,List.mem_cons_self,?_⟩,
      hm,he,?_,?_,?_⟩
    · simp [sprout_names,Term.names]
    · rw [Equation.mk_comm (.name 1) (.name 5)]
      exact .refl _
    · simp [middle,emitted,cfg,Term.subst]
    · simp [emitted,cfg,ss,sg,arg,Term.subst]
  exact .symm (.trans (.indirection first) (.trans (.indirection second) (.indirection last)))

private theorem scheme (n : Nat) : ∃ a ∈ rules, a.Renaming (stemRule n) := by
  refine ⟨stemRule 0,List.mem_cons_self,fun i => i + n,fun _ _ h => Nat.add_right_cancel h,
    rfl,rfl,?_⟩
  change [Term.agent (K := Kind) .f [.name n], .name n] =
    [Term.agent (K := Kind) .f [.name 0], .name 0].map (Term.rename (fun i => i + n))
  simp [Term.rename]

/-- Both origins can be exhibited together even though the displayed
bottom has just one unordered equation. -/
theorem square_separate : Separate rules (arm true) (arm false) bottom := by
  refine ⟨_,_,scheme (x false),scheme (x true),stemRule_wf _,stemRule_wf _,
    slot false,slot true,?_,?_,
    [.name 5],[],unmixed true,unmixed false,unjoined⟩
  all_goals simp [slot,x,arg,Instance.Fresh,stemRule,Rule.names,sprout_names,ground_names,Term.names]

end Overlap.Marks
end TreeCalculus.Ix.Rev.Sal.Net

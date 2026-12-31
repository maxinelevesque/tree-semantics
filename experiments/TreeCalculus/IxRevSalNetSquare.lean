/-
A closing peak for one stem rule. The instances disagree as net classes,
even though their complete contributions agree in the quotient. Both
instances arise by firing one of two different pairs in the same net.
-/
import TreeCalculus.IxRevSalNetWireValue

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap.Square
set_option maxHeartbeats 2000000

def rules := [stemRule 0]
def arg (b : Bool) : Term signature.Kind := if b then ground else .name 5
def pair (b : Bool) : Instance (stemRule 0) := ⟨[sprout (arg b), arg (!b)], rfl⟩
def seed (b : Bool) : Instance (stemRule 0) := ⟨[.name 7, arg b], rfl⟩

def active (x y : Term signature.Kind) : Equation signature.Kind :=
  Equation.mk (.agent .k [x]) (.agent .l [y])

def cfg (es : List (Equation signature.Kind)) : Configuration signature := ⟨[.name 5], es⟩

def top := cfg [active (.name 7) ground, active (.name 7) (.name 5)]
def fired (b : Bool) := cfg [Equation.mk (.name 7) (sprout (.name 0)),
  Equation.mk (arg b) (.name 0), active (.name 7) (arg (!b))]
def wired (b : Bool) := cfg [Equation.mk (.name 7) (sprout (arg b)), active (.name 7) (arg (!b))]
def arm (b : Bool) := cfg [active (sprout (arg b)) (arg (!b))]
def emitted (b : Bool) := cfg [Equation.mk (sprout (arg b)) (sprout (.name 0)),
  Equation.mk (arg (!b)) (.name 0)]
def bottom := cfg [Equation.mk (sprout ground) (sprout (.name 5))]

private theorem eqWF (u v : Term signature.Kind) :
    Equation.WF signature (Equation.mk u v) ↔ u.WF signature ∧ v.WF signature := Iff.rfl

private theorem eqCount (u v : Term signature.Kind) (n : Nat) :
    (Equation.mk u v).count n = u.names.count n + v.names.count n := rfl

private theorem activeWF (u v : Term signature.Kind) (hu : u.WF signature) (hv : v.WF signature) :
    Equation.WF signature (active u v) :=
  ⟨unary_wf .k rfl u hu, unary_wf .l rfl v hv⟩

private theorem both {A B : Type} (f : A → A → B) {a b c d : A}
    (h : a = c) (g : b = d) : f a b = f c d := by rw [h,g]

private theorem activeCount (u v : Term signature.Kind) (n : Nat) :
    (active u v).count n = u.names.count n + v.names.count n := by
  have single (sym : Kind) (x : Term signature.Kind) :
      (Term.agent (K := signature.Kind) sym [x]).names = x.names :=
    (Term.names_agent (K := signature.Kind) sym [x]).trans (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil])
  exact both Nat.add (congrArg (List.count n) (single .k u))
    (congrArg (List.count n) (single .l v))

private theorem sproutWF (u : Term signature.Kind) (hu : u.WF signature) :
    (sprout u).WF signature := unary_wf .f rfl u hu

private theorem endpoints (b : Bool) :
    top.WF ∧ (fired b).WF ∧ (wired b).WF ∧ (arm b).WF ∧ (emitted b).WF ∧ bottom.WF := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    refine ⟨by simp [top,fired,wired,arm,emitted,bottom,cfg],?_,?_⟩
    · cases b <;> simp [top,fired,wired,arm,emitted,bottom,cfg,arg,eqWF,
        activeWF,sproutWF,ground_wf]
    · intro n
      cases b <;> by_cases h : 5 = n <;> by_cases j : 7 = n <;> by_cases z : 0 = n <;>
        simp [top,fired,wired,arm,emitted,bottom,cfg,arg,activeCount,eqCount,sprout_names,
          ground_names,Term.names,h,j,z] <;> omega

private theorem valid (b : Bool) :
    (pair b).WF ∧ (pair b).Fresh ∧ (seed b).Fresh := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · cases b <;> simp [pair,arg,sproutWF,ground_wf]
  · intro n
    cases b <;> by_cases h : 5 = n <;> simp [pair,arg,sprout_names,ground_names,Term.names,h]
  · cases b <;> simp [pair,seed,arg,Instance.Fresh,stemRule,Rule.names,sprout_names,ground_names,Term.names]

private theorem identityRule : (stemRule 0).Renaming (stemRule 0) := by
  refine ⟨id, fun _ _ h => h, rfl, rfl, ?_⟩
  have hi : Term.rename (K := signature.Kind) id = id := funext Term.rename_id
  rw [hi,List.map_id]

private theorem substActive (x : Nat) (u a b : Term signature.Kind) :
    Equation.subst x u (active a b) = active (Term.subst x u a) (Term.subst x u b) := by
  exact both Equation.mk (Term.subst_agent (K := signature.Kind) x u .k [a])
    (Term.subst_agent (K := signature.Kind) x u .l [b])

private theorem substSprout (x : Nat) (u a : Term signature.Kind) :
    Term.subst x u (sprout a) = sprout (Term.subst x u a) :=
  Term.subst_agent (K := signature.Kind) x u .f [a]

private theorem substGround (x : Nat) (u : Term signature.Kind) :
    Term.subst x u ground = ground :=
  Term.subst_agent (K := signature.Kind) x u .e []

/-- Fire either pair, eliminate the rule wire 0 and then the shared wire 7. -/
theorem from_top (b : Bool) : Repair.InteractionPlus rules top (arm b) := by
  obtain ⟨ht,hf,hw,ha,_,_⟩ := endpoints b
  have first : Interaction rules top (fired b) := by
    refine ⟨_,List.mem_cons_self,_,identityRule,stemRule_wf 0, seed b,
      [active (.name 7) (arg (!b))], (valid b).2.2, ht,hf,rfl,?_,.refl _⟩
    cases b
    · exact List.Perm.swap _ _ []
    · exact .refl _
  have wire : Indirection (fired b) (wired b) := by
    refine ⟨0,arg b,[Equation.mk (.name 7) (sprout (.name 0)),active (.name 7) (arg (!b))],
      by cases b <;> simp [arg,ground_names,Term.names],.inr ⟨_,List.mem_cons_self,?_⟩,
      hf,hw,?_,?_,?_⟩
    · simp [sprout_names,Term.names]
    · rw [Equation.mk_comm (.name 0) (arg b)]
      exact List.Perm.swap _ _ _
    · simp [wired,fired,cfg,Term.subst]
    · cases b <;> simp [wired,cfg,substActive,substSprout,substGround,arg,Term.subst]
  have join : Indirection (wired b) (arm b) := by
    refine ⟨7,sprout (arg b),[active (.name 7) (arg (!b))],
      by cases b <;> simp [arg,sprout_names,ground_names,Term.names],
      .inr ⟨_,List.mem_cons_self,?_⟩,hw,ha,.refl _,?_,?_⟩
    · simp [Equation.occurs_iff_count_pos,activeCount,Term.names]
      omega
    · simp [arm,wired,cfg,Term.subst]
    · cases b <;> simp [arm,cfg,substActive,substGround,arg,Term.subst]
  exact ⟨_,2,first,.step wire (.single join)⟩

/-- The two remaining interactions reach the very same unordered equation. -/
theorem to_bottom (b : Bool) : Interaction rules (arm b) (emitted b) ∧
    Indirection (emitted b) bottom := by
  obtain ⟨_,_,_,ha,he,hd⟩ := endpoints b
  refine ⟨⟨_,List.mem_cons_self,_,identityRule,stemRule_wf 0,pair b,[],(valid b).2.1,
    ha,he,rfl,.refl _,.refl _⟩,?_⟩
  refine ⟨0,arg (!b),[Equation.mk (sprout (arg b)) (sprout (.name 0))],
    by cases b <;> simp [arg,ground_names,Term.names],.inr ⟨_,List.mem_cons_self,?_⟩,
    he,hd,?_,?_,?_⟩
  · simp [sprout_names,Term.names]
  · rw [Equation.mk_comm (.name 0) (arg (!b))]
    exact List.Perm.swap _ _ []
  · simp [bottom,emitted,cfg,Term.subst]
  · cases b <;> simp [bottom,cfg,substSprout,substGround,arg,Term.subst]
    exact Equation.mk_comm _ _

/-- On the first side true equals the value of wire 5. On the second
side true must equal the value of the nullary e, which is false. -/
theorem distinct : ¬ Equivalent (arm true) (arm false) := by
  intro h
  have ok : Wire.Soluble (arm true) := by
    refine ⟨fun _ => true, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change Wire.value (fun _ => true) (.agent .k [sprout ground]) =
      Wire.value (fun _ => true) (.agent .l [.name 5])
    simp [Wire.value]
  obtain ⟨ρ,hρ⟩ := (Wire.soluble_iff h).mp ok
  have bad := hρ _ List.mem_cons_self
  change Wire.value ρ (.agent .k [sprout (.name 5)]) = Wire.value ρ (.agent .l [.agent .e []]) at bad
  simp [Wire.value] at bad

theorem contributions : Equivalent (emitted true) (emitted false) :=
  .trans (.indirection (to_bottom true).2) (.symm (.indirection (to_bottom false).2))

theorem isolated_failure : ¬ IsolatedInverse rules := by
  intro h
  have a := endpoints true
  have b := endpoints false
  exact distinct (h _ List.mem_cons_self _ List.mem_cons_self (pair true) (pair false)
    (valid true).1 (valid false).1 (valid true).2.1 (valid false).2.1
    (by intro he; cases he) (by intro he; cases he) [.name 5]
    a.2.2.2.1 b.2.2.2.1 a.2.2.2.2.1 b.2.2.2.2.1 contributions)

/-- Failure of isolated inverse uniqueness and a closing distinct peak
for the exact offending instances. No global diamond claim follows. -/
theorem closing_square :
    ¬ IsolatedInverse rules ∧ ¬ Equivalent (arm true) (arm false) ∧
    ∀ b, Repair.InteractionPlus rules top (arm b) ∧ Repair.InteractionPlus rules (arm b) bottom :=
  ⟨isolated_failure,distinct,fun b => ⟨from_top b,
    .of_interaction_indirection (to_bottom b).1 (to_bottom b).2⟩⟩

/-- The four edges also form one square in the original quotient step
relation. Literal reversibility places no obstacle to this example. -/
theorem net_square :
    Reversible rules ∧ Deterministic rules ∧ ¬ IsolatedInverse rules ∧
    ∃ P L R D : Object signature, L ≠ R ∧ Step rules P L ∧ Step rules P R ∧
      Step rules L D ∧ Step rules R D := by
  have sub : ∀ r ∈ rules, r ∈ table := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    simp [table]
  have rev : Reversible rules :=
    ⟨fun r hr s hs => reversible.1 r (sub r hr) s (sub s hs),
      fun r hr => reversible.2 r (sub r hr)⟩
  have det : Deterministic rules := fun r hr s hs => deterministic r (sub r hr) s (sub s hs)
  have left := endpoints true
  have right := endpoints false
  have hl := left.2.2.2.1
  have hr := right.2.2.2.1
  exact ⟨rev,det,isolated_failure, of top left.1, of _ hl, of _ hr, of bottom left.2.2.2.2.2,
    fun he => distinct ((of_eq_iff hl hr).mp he),
    step_of_plus _ _ (from_top true), step_of_plus _ _ (from_top false),
    step_of_plus _ _ (closing_square.2.2 true).2, step_of_plus _ _ (closing_square.2.2 false).2⟩

end TreeCalculus.Ix.Rev.Sal.Net.Overlap.Square

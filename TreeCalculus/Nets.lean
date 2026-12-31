/-
# Duplicators and erasers on trees: a small interaction system

`Tree.EvalW` charges an essential copy the size of the value copied and a
routing copy nothing, on the argument that in an interaction net copying a
value of size `s` takes about `s` interactions and that a duplicator one of
whose outputs is erased can be simplified to a wire. This module turns that
argument into theorems about a model of the duplicator fragment of an
interaction net. It is a model of that fragment, not of disp's reducer.

The agents are the three tree constructors (arity 0, 1, 2), a duplicator δ
with one input and two outputs, and an eraser ε. A constructor's principal
port faces its consumer; δ's and ε's principal ports face their input. The
interactions are the standard ones: δ meeting a constructor copies it onto both
outputs and puts a δ on each of its children; ε meeting a constructor erases it
and puts an ε on each child.

**Representation.** The fragment is polarised: constructors produce, δ and ε
consume, so every wire runs from a producer to a consumer. A net is then given
by the wire on each consumer's principal port, written as a term `W` built
from constructors and `port n i`, the `i`-th output of the duplicator `n`
(the textual form of interaction nets, with agents as equations). Agents are
named by paths: δ named `n` meeting a constructor creates δs named
`n ++ [false]` and `n ++ [true]`. Names therefore do not depend on the order
of interactions, and stores are functions from names, so commuting two
interactions gives equal nets, not nets equal up to renaming. Well-formedness
(`WF`) asks that the names in use form an antichain for the prefix order;
validity (`Valid`) asks that every port that occurs names a duplicator that is
present. Confluence needs only `WF`; the shortcut needs both.

What general interaction nets have that this model lacks: free input wires
and agents other than the five above; principal-to-principal pairs among δ
and ε (annihilation of two δs, δ meeting ε), which cannot arise when both
consume; and any check of linearity: substitution replaces every occurrence
of a port, which in a linear net is the one wire. Cycles are not excluded but
play no role.

* `W`, `Net`, `Step`, `Steps`, `Normal`   wires, nets, interactions, normal forms
* `WF`                          the agents' names form an antichain
* `Valid`, `Step.valid`, `Valid.fresh`   every port names a present duplicator; preserved
                                by interactions; with `WF`, every duplicator is fresh
* `diamond`                     **strong confluence: two distinct interactions close in one
                                step each**
* `Steps.confluent`, `Steps.unique`   **the normal form and the number of interactions do
                                not depend on the order**, and no reduction is longer
* `copy_run`, `erase_run`       a δ (an ε) on a tree `t` inside any net disappears in
                                exactly `size t` interactions, leaving copies of `t` on its
                                outputs (leaving nothing)
* `copy_tree`, `copy_tree_unique`   **copying a tree of size `s` takes exactly `s`
                                interactions and yields two copies**, in every order
* `short`, `short_run`, `short_sound`   **the shortcut rule (δ with an ε on one output
                                ⇒ wire) is sound in a well-formed valid net: same normal
                                form, `2 · size t` fewer interactions**
* `short_sound_fresh`           the same under `WF` and the freshness of the duplicator
* `valid_needed`                without validity, the shortcut can change the normal form
* `route_tree`, `routeNet_short`   a routing copy reduces to a wire in `2 · s` interactions,
                                and the shortcut makes it one in none
* `CopyCost`, `RouteCost`, `EvalI`, `evalI_iff_evalW`, `EvalI.det`   **`EvalW`'s
                                duplication cost is exactly the interaction count of the
                                duplicators of the essential copies, routing copies
                                shortcut to wires that cost none; the count is determined**
* `graded_netcost`              a binder of grade at most 1 compiles to a closure whose
                                duplicators cost exactly its body's interactions
* `wf_needed`                   without the antichain condition, two orders reach different
                                normal forms

Not proved: anything about disp's reducer, whose source this model does not
follow. That the duplicator of a routing copy (`Tree.Ignores` on one side) in
fact has an eraser on that output in disp's net remains argued: `EvalI`
connects the cost model to the interactions of a δ on the copied value, not
the evaluation of tree calculus to a net. The shortcut is proved sound when
δ's input is already a tree (`short_sound`); applying it while the input is
still being produced by other duplicators is not treated. Linearity is not
proved to be preserved; `WF` is (`Step.wf`), and so is `Valid`. Whether a
copy is routing is decided by `Tree.Ignores`, which is not decidable in
general: the model counts interactions of a net in which every routing copy
has been shortcut, not of a net built by an algorithm.
-/
import TreeCalculus.Optimal

namespace TreeCalculus
namespace INet

/-! ## Wires, agents and nets -/

/-- Names of agents: paths. An agent named `n` that meets a constructor
creates agents named `n ++ [false]` and `n ++ [true]` for the children. -/
abbrev Name := List Bool

/-- What arrives on a wire, seen from the agent or output port it feeds: a
tree of constructor agents whose leaves are constructors of arity zero or
auxiliary ports of duplicators (`port n i`, the `i`-th output of the
duplicator named `n`). -/
inductive W where
  | leaf : W
  | stem : W → W
  | fork : W → W → W
  | port : Name → Bool → W
  deriving DecidableEq, Repr

namespace W

/-- A tree, as a net of constructor agents. -/
def ofTree : Tree → W
  | .leaf => leaf
  | .stem t => stem (ofTree t)
  | .fork t s => fork (ofTree t) (ofTree s)

/-- The head agent is a constructor: its principal port faces whoever consumes
the wire. -/
def isCons : W → Bool
  | port _ _ => false
  | _ => true

/-- The children of the head constructor. -/
def child : W → Bool → Option W
  | stem a, false => some a
  | fork a _, false => some a
  | fork _ b, true => some b
  | _, _ => none

/-- The `i`-th copy made by the duplicator named `n` of the head constructor:
the same constructor, whose children are the `i`-th outputs of the
duplicators created for the children. -/
def head (n : Name) (i : Bool) : W → W
  | leaf => leaf
  | stem _ => stem (port (n ++ [false]) i)
  | fork _ _ => fork (port (n ++ [false]) i) (port (n ++ [true]) i)
  | port m j => port m j

/-- Reconnect the outputs of the duplicator `n`: its `i`-th output now
receives `f i`. -/
def subst (n : Name) (f : Bool → W) : W → W
  | leaf => leaf
  | stem a => stem (subst n f a)
  | fork a b => fork (subst n f a) (subst n f b)
  | port m i => if m = n then f i else port m i

/-- No auxiliary port whose name satisfies `P` occurs. -/
def Free (P : Name → Prop) : W → Prop
  | leaf => True
  | stem a => Free P a
  | fork a b => Free P a ∧ Free P b
  | port m _ => ¬ P m

/-- The child of the head constructor that a duplicator or eraser named `n`
passes to the agent named `x`. -/
def childAt (t : W) (n x : Name) : Option W :=
  if x = n ++ [false] then t.child false else if x = n ++ [true] then t.child true else none

end W

/-- A store of agents of one kind: the agent named `x`, if present, has the
wire `S x` on its principal port. -/
abbrev Store := Name → Option W

/-- A net of the fragment: duplicators, erasers, and the wires on the free
output ports. -/
structure Net where
  dup : Store
  era : Store
  out : List W

theorem Net.ext' {A B : Net} (h1 : ∀ x, A.dup x = B.dup x) (h2 : ∀ x, A.era x = B.era x)
    (h3 : A.out = B.out) : A = B := by
  cases A; cases B
  simp only at h1 h2 h3
  have e1 := funext h1
  have e2 := funext h2
  subst e1 e2 h3
  rfl

/-- The agent named `n` has met the constructor `t`: it is gone, and agents
of the same kind sit on the children of `t`. -/
def kids (n : Name) (t : W) (S : Store) : Store := fun x =>
  if x = n then none else (t.childAt n x).or (S x)

/-- The reconnection made when the duplicator `n` meets `t`. -/
def sig (n : Name) (t : W) : W → W := W.subst n (fun i => t.head n i)

/-- The interaction of the duplicator `n` with the constructor `t` on its
principal port: the constructor is copied onto both outputs and duplicators
are created on its children. -/
def fireDup (N : Net) (n : Name) (t : W) : Net where
  dup := fun x => (kids n t N.dup x).map (sig n t)
  era := fun x => (N.era x).map (sig n t)
  out := N.out.map (sig n t)

/-- The interaction of the eraser `n` with the constructor `t`: the
constructor is erased and erasers are created on its children. -/
def fireEra (N : Net) (n : Name) (t : W) : Net :=
  { N with era := kids n t N.era }

/-- One interaction: a duplicator or an eraser whose principal port faces a
constructor. -/
inductive Step : Net → Net → Prop where
  | dup {N : Net} {n : Name} {t : W} : N.dup n = some t → t.isCons = true →
      Step N (fireDup N n t)
  | era {N : Net} {n : Name} {t : W} : N.era n = some t → t.isCons = true →
      Step N (fireEra N n t)

/-- `k` interactions. -/
inductive Steps : Net → Nat → Net → Prop where
  | refl (N : Net) : Steps N 0 N
  | step {N N' N'' : Net} {k : Nat} : Step N N' → Steps N' k N'' → Steps N (k + 1) N''

/-- A net with no active pair. -/
def Normal (N : Net) : Prop := ∀ N', ¬ Step N N'

/-! ## Lemmas on wires -/

namespace W

theorem subst_ofTree (n : Name) (f : Bool → W) (t : Tree) : (ofTree t).subst n f = ofTree t := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [ofTree, subst, ih]
  | fork t s ih1 ih2 => simp only [ofTree, subst, ih1, ih2]

theorem free_ofTree (P : Name → Prop) (t : Tree) : (ofTree t).Free P := by
  induction t with
  | leaf => trivial
  | stem t ih => exact ih
  | fork t s ih1 ih2 => exact ⟨ih1, ih2⟩

theorem isCons_ofTree (t : Tree) : (ofTree t).isCons = true := by
  cases t <;> rfl

theorem subst_comm {n m : Name} {f g : Bool → W} (hnm : n ≠ m)
    (hf : ∀ i, (f i).subst m g = f i) (hg : ∀ i, (g i).subst n f = g i) :
    ∀ w : W, (w.subst n f).subst m g = (w.subst m g).subst n f
  | leaf => rfl
  | stem a => by simp only [subst, subst_comm hnm hf hg a]
  | fork a b => by simp only [subst, subst_comm hnm hf hg a, subst_comm hnm hf hg b]
  | port p i => by
    by_cases h1 : p = n
    · subst h1
      have : p ≠ m := hnm
      simp [subst, this, hf]
    · by_cases h2 : p = m
      · subst h2
        simp [subst, h1, hg]
      · simp [subst, h1, h2]

theorem isCons_subst {t : W} (ht : t.isCons = true) (n : Name) (f : Bool → W) :
    (t.subst n f).isCons = true := by
  cases t <;> simp_all [isCons, subst]

theorem head_subst {t : W} (ht : t.isCons = true) (n m : Name) (f : Bool → W) (i : Bool) :
    (t.subst n f).head m i = t.head m i := by
  cases t <;> simp_all [isCons, subst, head]

theorem child_subst {t : W} (ht : t.isCons = true) (n : Name) (f : Bool → W) (b : Bool) :
    (t.subst n f).child b = (t.child b).map (subst n f) := by
  cases t <;> cases b <;> simp_all [isCons, subst, child]

theorem childAt_subst {t : W} (ht : t.isCons = true) (n : Name) (f : Bool → W) (m x : Name) :
    (t.subst n f).childAt m x = (t.childAt m x).map (subst n f) := by
  unfold childAt
  by_cases h1 : x = m ++ [false] <;> by_cases h2 : x = m ++ [true] <;> simp [h1, h2, child_subst ht]

/-- The copy of a head constructor does not mention the duplicator `m` unless
`m` is a child of `n`. -/
theorem head_subst_fix {n m : Name} (h : ∀ b, m ≠ n ++ [b]) (t : W) (i : Bool) (g : Bool → W)
    (ht : t.isCons = true) : (t.head n i).subst m g = t.head n i := by
  have h0 := h false
  have h1 := h true
  cases t <;> simp_all [isCons, head, subst, Ne.symm h0, Ne.symm h1]

theorem free_mono {P Q : Name → Prop} (hPQ : ∀ m, Q m → P m) : ∀ {w : W}, w.Free P → w.Free Q
  | leaf, _ => trivial
  | stem a, h => free_mono hPQ (w := a) h
  | fork a b, h => ⟨free_mono hPQ (w := a) h.1, free_mono hPQ (w := b) h.2⟩
  | port m _, h => fun hq => h (hPQ m hq)

theorem free_subst {P : Name → Prop} {n : Name} {f : Bool → W} (hf : ∀ i, (f i).Free P) :
    ∀ {w : W}, w.Free P → (w.subst n f).Free P
  | leaf, _ => trivial
  | stem a, h => free_subst hf (w := a) h
  | fork a b, h => ⟨free_subst hf (w := a) h.1, free_subst hf (w := b) h.2⟩
  | port m i, h => by
    simp only [subst]
    split
    · exact hf i
    · exact h

end W

/-! ## Names, and strong confluence -/

/-- The names of the agents present in a store form an antichain for the
prefix order: no agent's name extends another's. -/
def Anti (S : Store) : Prop := ∀ n r, (S n).isSome → (S (n ++ r)).isSome → r = []

/-- Well-formed nets: the duplicators' names and the erasers' names each form
an antichain. -/
def WF (N : Net) : Prop := Anti N.dup ∧ Anti N.era

theorem Anti.ne_child {S : Store} (h : Anti S) {n m : Name} (hn : (S n).isSome) (hm : (S m).isSome)
    (b : Bool) : m ≠ n ++ [b] := by
  intro e
  subst e
  exact absurd (h n [b] hn hm) (by simp)

theorem child_ne_child {n m : Name} (hnm : n ≠ m) (b c : Bool) : n ++ [b] ≠ m ++ [c] :=
  fun e => hnm (List.append_inj' e rfl).1

theorem kids_comm {n m : Name} (hnm : n ≠ m) (hn : ∀ b, m ≠ n ++ [b]) (hm : ∀ b, n ≠ m ++ [b])
    (t u : W) (S : Store) (x : Name) : kids n t (kids m u S) x = kids m u (kids n t S) x := by
  have hk := child_ne_child hnm
  simp only [kids, W.childAt]
  by_cases h1 : x = n
  · subst h1
    simp [hnm, hm]
  by_cases h2 : x = m
  · subst h2
    simp [Ne.symm hnm, hn]
  by_cases h3 : x = n ++ [false]
  · subst h3
    simp [hk, Ne.symm (hn false)]
  by_cases h4 : x = n ++ [true]
  · subst h4
    simp [hk, Ne.symm (hn true)]
  by_cases h5 : x = m ++ [false]
  · subst h5
    simp [Ne.symm (hk _ _), Ne.symm (hm false)]
  by_cases h6 : x = m ++ [true]
  · subst h6
    simp [Ne.symm (hk _ _), Ne.symm (hm true)]
  simp [h1, h2, h3, h4, h5, h6]

theorem kids_map {t : W} (ht : t.isCons = true) (n m : Name) (g : Bool → W) (S : Store) (x : Name) :
    (kids n t S x).map (W.subst m g) = kids n (t.subst m g) (fun y => (S y).map (W.subst m g)) x := by
  simp only [kids]
  split
  · rfl
  · rw [Option.map_or, W.childAt_subst ht]

theorem kids_isSome {n x : Name} {t : W} {S : Store} (h : (kids n t S x).isSome) :
    x ≠ n ∧ ((S x).isSome ∨ ∃ b, x = n ++ [b]) := by
  simp only [kids, W.childAt] at h
  by_cases h1 : x = n
  · simp [h1] at h
  refine ⟨h1, ?_⟩
  by_cases h3 : x = n ++ [false]
  · exact .inr ⟨false, h3⟩
  by_cases h4 : x = n ++ [true]
  · exact .inr ⟨true, h4⟩
  simp [h1, h3, h4] at h
  exact .inl (by simp [h])

theorem prefix_of_child {y r n : Name} {b : Bool} (h : y ++ r = n ++ [b]) :
    r = [] ∨ ∃ r', y ++ r' = n := by
  rcases List.eq_nil_or_concat r with h0 | ⟨r', c, h0⟩
  · exact .inl h0
  · refine .inr ⟨r', ?_⟩
    subst h0
    rw [List.concat_eq_append, ← List.append_assoc] at h
    exact (List.append_inj' h rfl).1

theorem Anti.kids {S : Store} (h : Anti S) {n : Name} (hn : (S n).isSome) (t : W) :
    Anti (kids n t S) := by
  intro y r hy hyr
  obtain ⟨hy1, hy2⟩ := kids_isSome hy
  obtain ⟨hr1, hr2⟩ := kids_isSome hyr
  rcases hy2 with hy2 | ⟨b, rfl⟩ <;> rcases hr2 with hr2 | ⟨c, hc⟩
  · exact h _ _ hy2 hr2
  · rcases prefix_of_child hc with h0 | ⟨r', hr'⟩
    · exact h0
    · subst hr'
      have := h y r' hy2 hn
      subst this
      exact absurd (List.append_nil y).symm hy1
  · have := h n (b :: r) hn (by simpa using hr2)
    simp at this
  · have := congrArg List.length hc
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero (by omega)

theorem Anti.map {S : Store} (h : Anti S) (f : W → W) : Anti (fun x => (S x).map f) := by
  intro n r h1 h2
  exact h n r (by simpa using h1) (by simpa using h2)

theorem Step.wf {N N' : Net} (hN : WF N) (h : Step N N') : WF N' := by
  cases h with
  | dup hn _ =>
    exact ⟨(hN.1.kids (by simp [hn]) _).map _, hN.2.map _⟩
  | era hn _ =>
    exact ⟨hN.1, hN.2.kids (by simp [hn]) _⟩

theorem Steps.wf {N N' : Net} {k : Nat} (hN : WF N) (h : Steps N k N') : WF N' := by
  induction h with
  | refl => exact hN
  | step h1 _ ih => exact ih (h1.wf hN)

theorem sig_isCons {t u : W} (ht : t.isCons = true) (n : Name) : (sig n u t).isCons = true :=
  W.isCons_subst ht _ _

/-- The reconnection made by a duplicator depends only on the head of what it met. -/
theorem sig_subst {t : W} (ht : t.isCons = true) (n m : Name) (g : Bool → W) :
    sig n (t.subst m g) = sig n t := by
  unfold sig
  congr 1
  funext i
  exact W.head_subst ht _ _ _ _

/-- Two interactions with distinct duplicators commute. -/
theorem fireDup_comm {N : Net} {n m : Name} {t u : W} (hA : Anti N.dup) (hn : N.dup n = some t)
    (hm : N.dup m = some u) (hnm : n ≠ m) (ht : t.isCons = true) (hu : u.isCons = true) :
    fireDup (fireDup N n t) m (sig n t u) = fireDup (fireDup N m u) n (sig m u t) := by
  have hns : (N.dup n).isSome := by simp [hn]
  have hms : (N.dup m).isSome := by simp [hm]
  have c1 := hA.ne_child hns hms
  have c2 := hA.ne_child hms hns
  have e1 : sig m (sig n t u) = sig m u := sig_subst hu _ _ _
  have e2 : sig n (sig m u t) = sig n t := sig_subst ht _ _ _
  have comm : ∀ w, sig m u (sig n t w) = sig n t (sig m u w) :=
    W.subst_comm hnm (fun i => W.head_subst_fix c1 t i _ ht)
      (fun i => W.head_subst_fix c2 u i _ hu)
  apply Net.ext'
  · intro x
    simp only [fireDup, e1, e2]
    have k1 : kids m (sig n t u) (fun y => (kids n t N.dup y).map (sig n t)) x
        = (kids m u (kids n t N.dup) x).map (sig n t) := (kids_map hu m n _ _ x).symm
    have k2 : kids n (sig m u t) (fun y => (kids m u N.dup y).map (sig m u)) x
        = (kids n t (kids m u N.dup) x).map (sig m u) := (kids_map ht n m _ _ x).symm
    rw [k1, k2, Option.map_map, Option.map_map, kids_comm hnm c1 c2]
    congr 1
    funext w
    exact comm w
  · intro x
    simp only [fireDup, e1, e2, Option.map_map]
    congr 1
    funext w
    exact comm w
  · simp only [fireDup, e1, e2, List.map_map]
    congr 1
    funext w
    exact comm w

/-- Two interactions with distinct erasers commute. -/
theorem fireEra_comm {N : Net} {n m : Name} {t u : W} (hA : Anti N.era) (hn : N.era n = some t)
    (hm : N.era m = some u) (hnm : n ≠ m) :
    fireEra (fireEra N n t) m u = fireEra (fireEra N m u) n t := by
  have hns : (N.era n).isSome := by simp [hn]
  have hms : (N.era m).isSome := by simp [hm]
  apply Net.ext'
  · intro _; rfl
  · intro x
    exact (kids_comm hnm (hA.ne_child hns hms) (hA.ne_child hms hns) t u N.era x).symm
  · rfl

/-- An interaction with a duplicator and one with an eraser commute. -/
theorem fireDup_fireEra {N : Net} {n k : Name} {t u : W} (hu : u.isCons = true) :
    fireEra (fireDup N n t) k (sig n t u) = fireDup (fireEra N k u) n t := by
  apply Net.ext'
  · intro _; rfl
  · intro x
    simp only [fireEra, fireDup]
    unfold sig
    rw [kids_map hu]
  · rfl

/-- **Strong confluence (the one-step diamond).** Two distinct interactions
from a well-formed net can each be followed by one interaction to the same
net. -/
theorem diamond {N A B : Net} (hN : WF N) (hA : Step N A) (hB : Step N B) :
    A = B ∨ ∃ C, Step A C ∧ Step B C := by
  cases hA with
  | @dup n t hn ht =>
    cases hB with
    | @dup m u hm hu =>
      by_cases hnm : n = m
      · subst hnm
        rw [hn] at hm
        cases hm
        exact .inl rfl
      · right
        have hns : (N.dup n).isSome := by simp [hn]
        have hms : (N.dup m).isSome := by simp [hm]
        refine ⟨fireDup (fireDup N n t) m (sig n t u), ?_, ?_⟩
        · refine Step.dup (t := sig n t u) ?_ (sig_isCons hu n)
          simp [fireDup, kids, W.childAt, Ne.symm hnm, hN.1.ne_child hns hms, hm]
        · rw [fireDup_comm hN.1 hn hm hnm ht hu]
          refine Step.dup (t := sig m u t) ?_ (sig_isCons ht m)
          simp [fireDup, kids, W.childAt, hnm, hN.1.ne_child hms hns, hn]
    | @era k u hk hu =>
      right
      refine ⟨_, Step.era (n := k) (t := sig n t u) (by simp [fireDup, hk]) (sig_isCons hu n), ?_⟩
      rw [fireDup_fireEra hu]
      exact Step.dup hn ht
  | @era k u hk hu =>
    cases hB with
    | @dup n t hn ht =>
      right
      refine ⟨_, ?_, Step.era (n := k) (t := sig n t u) (by simp [fireDup, hk]) (sig_isCons hu n)⟩
      rw [fireDup_fireEra hu]
      exact Step.dup hn ht
    | @era l v hl hv =>
      by_cases hkl : k = l
      · subst hkl
        rw [hk] at hl
        cases hl
        exact .inl rfl
      · right
        have hks : (N.era k).isSome := by simp [hk]
        have hls : (N.era l).isSome := by simp [hl]
        refine ⟨fireEra (fireEra N k u) l v, ?_, ?_⟩
        · refine Step.era (t := v) ?_ hv
          simp [fireEra, kids, W.childAt, Ne.symm hkl, hN.2.ne_child hks hls, hl]
        · rw [fireEra_comm hN.2 hk hl hkl]
          refine Step.era (t := u) ?_ hu
          simp [fireEra, kids, W.childAt, hkl, hN.2.ne_child hls hks, hk]

/-! ## Consequences: the normal form and the count do not depend on the order -/

theorem Steps.trans {A B C : Net} {j k : Nat} (h1 : Steps A j B) (h2 : Steps B k C) :
    Steps A (j + k) C := by
  induction h1 with
  | refl => simpa using h2
  | step s _ ih => rw [Nat.add_right_comm]; exact .step s (ih h2)

theorem Steps.single {A B : Net} (h : Step A B) : Steps A 1 B := .step h (.refl B)

theorem Steps.of_normal {A B : Net} {k : Nat} (hA : Normal A) (h : Steps A k B) : k = 0 ∧ B = A := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step s _ => exact absurd s (hA _)

/-- From a well-formed net that reaches a normal form `F` in `m` interactions,
every interaction leaves a net that reaches `F` in `m - 1`. -/
theorem Steps.residual {N F C : Net} {m : Nat} (hN : WF N) (h : Steps N m F) (hF : Normal F)
    (hC : Step N C) : ∃ m', m = m' + 1 ∧ Steps C m' F := by
  induction h generalizing C with
  | refl => exact absurd hC (hF _)
  | @step N B F k hB hk ih =>
    rcases diamond hN hB hC with e | ⟨D, hBD, hCD⟩
    · subst e; exact ⟨k, rfl, hk⟩
    · obtain ⟨k', rfl, hD⟩ := ih (hB.wf hN) hF hBD
      exact ⟨k' + 1, rfl, .step hCD hD⟩

/-- **The normal form and the number of interactions do not depend on the
order.** If a well-formed net reaches a normal form `F` in `m` interactions,
then any `k` interactions lead to a net that reaches `F` in `m - k` more; in
particular `k ≤ m`, every reduction terminates within `m` interactions, and
every reduction to a normal form ends in `F` after exactly `m`. -/
theorem Steps.confluent {N F C : Net} {m k : Nat} (hN : WF N) (h : Steps N m F) (hF : Normal F)
    (hC : Steps N k C) : k ≤ m ∧ Steps C (m - k) F := by
  induction hC generalizing m with
  | refl => simpa using h
  | @step N B C k hB _ ih =>
    obtain ⟨m', rfl, hB'⟩ := h.residual hN hF hB
    obtain ⟨h1, h2⟩ := ih (hB.wf hN) hB'
    exact ⟨by omega, by simpa [show m' + 1 - (k + 1) = m' - k by omega] using h2⟩

theorem Steps.unique {N F G : Net} {m k : Nat} (hN : WF N) (h : Steps N m F) (hF : Normal F)
    (hG' : Steps N k G) (hG : Normal G) : k = m ∧ G = F := by
  obtain ⟨h1, h2⟩ := h.confluent hN hF hG'
  obtain ⟨h3, h4⟩ := h2.of_normal hG
  exact ⟨by omega, h4.symm⟩

/-! ## Copying and erasing a tree -/

/-- `x` lies strictly below `n`: it is the name of an agent that `n` may
create, directly or not. -/
def Below (n x : Name) : Prop := ∃ b r, x = n ++ b :: r

theorem Below.length {n x : Name} (h : Below n x) : n.length < x.length := by
  obtain ⟨b, r, rfl⟩ := h
  simp

theorem below_child (n : Name) (b : Bool) : Below n (n ++ [b]) := ⟨b, [], rfl⟩

theorem Below.of_child {n x : Name} {c : Bool} (h : Below (n ++ [c]) x) : Below n x := by
  obtain ⟨b, r, rfl⟩ := h
  exact ⟨c, b :: r, by simp⟩

theorem Below.ne_self {n x : Name} (h : Below n x) : x ≠ n := by
  intro e; subst e; exact absurd h.length (Nat.lt_irrefl _)

theorem Below.ne_sibling {n x : Name} {c : Bool} (h : Below (n ++ [c]) x) (b : Bool) :
    x ≠ n ++ [b] := by
  intro e; subst e; have := h.length; simp at this

theorem not_below_sibling (n : Name) (b c : Bool) : ¬ Below (n ++ [c]) (n ++ [b]) :=
  fun h => h.ne_sibling b rfl

/-- Every wire held by the store satisfies `Free P`. -/
def SFree (P : Name → Prop) (S : Store) : Prop := ∀ x w, S x = some w → w.Free P

theorem SFree.map {P : Name → Prop} {S : Store} (h : SFree P S) {n : Name} {f : Bool → W}
    (hf : ∀ i, (f i).Free P) : SFree P (fun x => (S x).map (W.subst n f)) := by
  intro x w hx
  cases hS : S x with
  | none => simp [hS] at hx
  | some v =>
    simp only [hS, Option.map_some, Option.some.injEq] at hx
    subst hx
    exact W.free_subst hf (h x v hS)

theorem SFree.mono {P Q : Name → Prop} {S : Store} (h : SFree P S) (hPQ : ∀ m, Q m → P m) :
    SFree Q S := fun x w hx => W.free_mono hPQ (h x w hx)

theorem kids_some {n x : Name} {t w : W} {S : Store} (h : kids n t S x = some w) :
    (∃ b, t.child b = some w) ∨ S x = some w := by
  simp only [INet.kids, W.childAt] at h
  by_cases h1 : x = n
  · simp [h1] at h
  by_cases h3 : x = n ++ [false]
  · cases hc : t.child false <;> simp_all
  by_cases h4 : x = n ++ [true]
  · cases hc : t.child true <;> simp_all
  simp_all

theorem SFree.kids {P : Name → Prop} {S : Store} (h : SFree P S) (n : Name) {t : W}
    (ht : ∀ b w, t.child b = some w → w.Free P) : SFree P (kids n t S) := by
  intro x w hx
  rcases kids_some hx with ⟨b, hb⟩ | hS
  · exact ht b w hb
  · exact h x w hS

theorem child_ofTree {t : Tree} {b : Bool} {w : W} (h : (W.ofTree t).child b = some w) :
    ∃ s : Tree, w = W.ofTree s := by
  cases t <;> cases b <;> simp [W.ofTree, W.child] at h <;> exact ⟨_, h.symm⟩

/-- No agent below `n` is present, and no auxiliary port of a duplicator below
`n` occurs: the duplicator `n` can create its descendants without
interference. -/
def Fresh (N : Net) (n : Name) : Prop :=
  (∀ x, Below n x → N.dup x = none) ∧ SFree (Below n) N.dup ∧ SFree (Below n) N.era ∧
    ∀ w ∈ N.out, w.Free (Below n)

/-- The duplicator `n` is removed and `u` is connected to both of its outputs. -/
def supply (N : Net) (n : Name) (u : W) : Net where
  dup := fun x => if x = n then none else (N.dup x).map (W.subst n fun _ => u)
  era := fun x => (N.era x).map (W.subst n fun _ => u)
  out := N.out.map (W.subst n fun _ => u)

theorem head_free {n : Name} {c : Bool} (t : Tree) (i : Bool) :
    ((W.ofTree t).head n i).Free (Below (n ++ [c])) := by
  cases t with
  | leaf => trivial
  | stem a => exact not_below_sibling n false c
  | fork a b => exact ⟨not_below_sibling n false c, not_below_sibling n true c⟩

theorem Fresh.fire {N : Net} {n : Name} {t : Tree} (hN : Fresh N n) (c : Bool) :
    Fresh (fireDup N n (W.ofTree t)) (n ++ [c]) := by
  obtain ⟨h1, h2, h3, h4⟩ := hN
  have hc : ∀ m, Below (n ++ [c]) m → Below n m := fun _ h => h.of_child
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [fireDup, INet.kids, W.childAt, hx.of_child.ne_self, hx.ne_sibling, ite_false,
      Option.none_or, h1 x hx.of_child, Option.map_none]
  · refine SFree.map (SFree.kids (h2.mono hc) n ?_) (fun i => head_free _ i)
    intro b w hw
    obtain ⟨s, rfl⟩ := child_ofTree hw
    exact W.free_ofTree _ _
  · exact SFree.map (h3.mono hc) (fun i => head_free _ i)
  · intro w hw
    simp only [fireDup, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact W.free_subst (fun i => head_free _ i) (W.free_mono hc (h4 v hv))

theorem Fresh.supply {N : Net} {m n : Name} {t : Tree} (hN : Fresh N m) :
    Fresh (supply N n (W.ofTree t)) m := by
  obtain ⟨h1, h2, h3, h4⟩ := hN
  refine ⟨?_, ?_, SFree.map h3 (fun _ => W.free_ofTree _ _), ?_⟩
  · intro x hx
    simp only [INet.supply, h1 x hx, Option.map_none]
    split <;> rfl
  · intro x w hx
    simp only [INet.supply] at hx
    split at hx
    · simp at hx
    · exact SFree.map h2 (fun _ => W.free_ofTree _ _) x w hx
  · intro w hw
    simp only [INet.supply, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact W.free_subst (fun _ => W.free_ofTree _ _) (h4 v hv)

theorem W.subst_subst_below {n n' : Name} (hb : Below n n') (f g : Bool → W) :
    ∀ {w : W}, w.Free (Below n) → (w.subst n f).subst n' g = w.subst n (fun i => (f i).subst n' g)
  | leaf, _ => rfl
  | stem a, h => by simp only [subst, subst_subst_below hb f g (w := a) h]
  | fork a b, h => by
    simp only [subst, subst_subst_below hb f g (w := a) h.1, subst_subst_below hb f g (w := b) h.2]
  | port m i, h => by
    simp only [subst]
    by_cases e : m = n
    · simp [e]
    · have : m ≠ n' := by rintro rfl; exact h hb
      simp [e, subst, this]

/-- Rewrite every wire of a net by a function that is fixed on free wires. -/
theorem map_congr_free {P : Name → Prop} {S : Store} (hS : SFree P S) {f g : W → W}
    (hfg : ∀ w, w.Free P → f w = g w) (x : Name) : (S x).map f = (S x).map g := by
  cases h : S x with
  | none => rfl
  | some w => simp [hfg w (hS x w h)]

theorem child_ne_self (n : Name) (b : Bool) : n ++ [b] ≠ n := fun e => (below_child n b).ne_self e

/-- What the two outputs of a duplicator receive after it has copied a stem
and the child duplicator has finished. -/
theorem comp_stem (n : Name) (a : Tree) {w : W} (hw : w.Free (Below n)) :
    (sig n (W.ofTree (.stem a)) w).subst (n ++ [false]) (fun _ => W.ofTree a)
      = w.subst n (fun _ => W.ofTree (.stem a)) := by
  unfold sig
  rw [W.subst_subst_below (below_child n false) _ _ hw]
  congr 1
  funext i
  simp [W.ofTree, W.head, W.subst]

theorem comp_fork (n : Name) (a b : Tree) {w : W} (hw : w.Free (Below n)) :
    ((sig n (W.ofTree (.fork a b)) w).subst (n ++ [false]) (fun _ => W.ofTree a)).subst
        (n ++ [true]) (fun _ => W.ofTree b)
      = w.subst n (fun _ => W.ofTree (.fork a b)) := by
  unfold sig
  rw [W.subst_subst_below (below_child n false) _ _ hw,
    W.subst_subst_below (below_child n true) _ _ hw]
  congr 1
  funext i
  simp [W.ofTree, W.head, W.subst, W.subst_ofTree]

theorem fireDup_leaf (N : Net) (n : Name) : fireDup N n W.leaf = supply N n W.leaf := by
  apply Net.ext'
  · intro x
    by_cases h : x = n
    · simp [fireDup, INet.supply, INet.kids, h]
    · simp [fireDup, INet.supply, INet.kids, W.childAt, W.child, h, sig, W.head]
  · intro x; simp [fireDup, INet.supply, sig, W.head]
  · simp [fireDup, INet.supply, sig, W.head]

/-- **Copying a tree.** A duplicator named `n` whose principal port faces a
tree `t` reaches, in exactly `size t` interactions, the net in which it is
gone and both of its outputs receive `t`; nothing else changes. -/
theorem copy_run (t : Tree) : ∀ (N : Net) (n : Name), N.dup n = some (W.ofTree t) → Fresh N n →
    Steps N (Tree.size t) (supply N n (W.ofTree t)) := by
  induction t with
  | leaf =>
    intro N n hn _
    show Steps N 1 (supply N n W.leaf)
    rw [← fireDup_leaf]
    exact Steps.single (Step.dup hn rfl)
  | stem a ih =>
    intro N n hn hF
    have hs : Step N (fireDup N n (W.ofTree (.stem a))) := Step.dup hn rfl
    have h0 : (fireDup N n (W.ofTree (.stem a))).dup (n ++ [false]) = some (W.ofTree a) := by
      simp [fireDup, INet.kids, W.childAt, W.ofTree, W.child, sig, W.subst_ofTree]
    have hr := ih _ _ h0 (hF.fire false)
    have e : supply (fireDup N n (W.ofTree (.stem a))) (n ++ [false]) (W.ofTree a)
        = supply N n (W.ofTree (.stem a)) := by
      obtain ⟨h1, h2, h3, h4⟩ := hF
      apply Net.ext'
      · intro x
        by_cases e0 : x = n ++ [false]
        · subst e0
          simp [INet.supply, h1 _ (below_child n false)]
        by_cases en : x = n
        · subst en
          simp [INet.supply, fireDup, INet.kids, Ne.symm (child_ne_self x false)]
        by_cases e1 : x = n ++ [true]
        · subst e1
          simp [INet.supply, fireDup, INet.kids, W.childAt, W.ofTree, W.child,
            h1 _ (below_child n true)]
        simp only [INet.supply, fireDup, INet.kids, W.childAt, e0, en, e1, ite_false,
          Option.none_or, Option.map_map]
        exact map_congr_free h2 (fun w hw => comp_stem n a hw) x
      · intro x
        simp only [INet.supply, fireDup, Option.map_map]
        exact map_congr_free h3 (fun w hw => comp_stem n a hw) x
      · simp only [INet.supply, fireDup, List.map_map]
        exact List.map_congr_left (fun w hw => comp_stem n a (h4 w hw))
    rw [← e]
    exact Steps.step hs hr
  | fork a b iha ihb =>
    intro N n hn hF
    have hs : Step N (fireDup N n (W.ofTree (.fork a b))) := Step.dup hn rfl
    have h0 : (fireDup N n (W.ofTree (.fork a b))).dup (n ++ [false]) = some (W.ofTree a) := by
      simp [fireDup, INet.kids, W.childAt, W.ofTree, W.child, sig, W.subst_ofTree]
    have ra := iha _ _ h0 (hF.fire false)
    have h1' : (supply (fireDup N n (W.ofTree (.fork a b))) (n ++ [false]) (W.ofTree a)).dup
        (n ++ [true]) = some (W.ofTree b) := by
      simp [INet.supply, fireDup, INet.kids, W.childAt, W.ofTree, W.child, sig, W.subst_ofTree]
    have rb := ihb _ _ h1' (hF.fire true).supply
    have e : supply (supply (fireDup N n (W.ofTree (.fork a b))) (n ++ [false]) (W.ofTree a))
        (n ++ [true]) (W.ofTree b) = supply N n (W.ofTree (.fork a b)) := by
      obtain ⟨h1, h2, h3, h4⟩ := hF
      apply Net.ext'
      · intro x
        by_cases e1 : x = n ++ [true]
        · subst e1
          simp [INet.supply, h1 _ (below_child n true)]
        by_cases e0 : x = n ++ [false]
        · subst e0
          simp [INet.supply, h1 _ (below_child n false)]
        by_cases en : x = n
        · subst en
          simp [INet.supply, fireDup, INet.kids, Ne.symm (child_ne_self x false),
            Ne.symm (child_ne_self x true)]
        simp only [INet.supply, fireDup, INet.kids, W.childAt, e0, en, e1, ite_false,
          Option.none_or, Option.map_map]
        exact map_congr_free h2 (fun w hw => comp_fork n a b hw) x
      · intro x
        simp only [INet.supply, fireDup, Option.map_map]
        exact map_congr_free h3 (fun w hw => comp_fork n a b hw) x
      · simp only [INet.supply, fireDup, List.map_map]
        exact List.map_congr_left (fun w hw => comp_fork n a b (h4 w hw))
    rw [← e]
    have := Steps.step hs (ra.trans rb)
    simpa [Tree.size, Nat.add_right_comm] using this

/-- The eraser `k` removed. -/
def unera (N : Net) (k : Name) : Net := { N with era := fun x => if x = k then none else N.era x }

/-- **Erasing a tree.** An eraser named `k` whose principal port faces a tree
`t` disappears in exactly `size t` interactions; nothing else changes. -/
theorem erase_run (t : Tree) : ∀ (N : Net) (k : Name), N.era k = some (W.ofTree t) →
    (∀ x, Below k x → N.era x = none) → Steps N (Tree.size t) (unera N k) := by
  induction t with
  | leaf =>
    intro N k hk _
    have e : fireEra N k W.leaf = unera N k := by
      apply Net.ext'
      · intro _; rfl
      · intro x
        by_cases h : x = k <;> simp [fireEra, unera, INet.kids, W.childAt, W.child, h]
      · rfl
    rw [← e]
    exact Steps.single (Step.era hk rfl)
  | stem a ih =>
    intro N k hk hb
    have hs : Step N (fireEra N k (W.ofTree (.stem a))) := Step.era hk rfl
    have h0 : (fireEra N k (W.ofTree (.stem a))).era (k ++ [false]) = some (W.ofTree a) := by
      simp [fireEra, INet.kids, W.childAt, W.ofTree, W.child]
    have hb0 : ∀ x, Below (k ++ [false]) x → (fireEra N k (W.ofTree (.stem a))).era x = none := by
      intro x hx
      simp [fireEra, INet.kids, W.childAt, hx.of_child.ne_self, hx.ne_sibling, hb x hx.of_child]
    have e : unera (fireEra N k (W.ofTree (.stem a))) (k ++ [false]) = unera N k := by
      apply Net.ext'
      · intro _; rfl
      · intro x
        by_cases e0 : x = k ++ [false]
        · subst e0; simp [unera, hb _ (below_child k false)]
        by_cases e1 : x = k ++ [true]
        · subst e1; simp [unera, fireEra, INet.kids, W.childAt, W.ofTree, W.child]
        simp [unera, fireEra, INet.kids, W.childAt, e0, e1]
      · rfl
    rw [← e]
    exact Steps.step hs (ih _ _ h0 hb0)
  | fork a b iha ihb =>
    intro N k hk hb
    have hs : Step N (fireEra N k (W.ofTree (.fork a b))) := Step.era hk rfl
    have h0 : (fireEra N k (W.ofTree (.fork a b))).era (k ++ [false]) = some (W.ofTree a) := by
      simp [fireEra, INet.kids, W.childAt, W.ofTree, W.child]
    have hb0 : ∀ x, Below (k ++ [false]) x → (fireEra N k (W.ofTree (.fork a b))).era x = none := by
      intro x hx
      simp [fireEra, INet.kids, W.childAt, hx.of_child.ne_self, hx.ne_sibling, hb x hx.of_child]
    have h1 : (unera (fireEra N k (W.ofTree (.fork a b))) (k ++ [false])).era (k ++ [true])
        = some (W.ofTree b) := by
      simp [unera, fireEra, INet.kids, W.childAt, W.ofTree, W.child]
    have hb1 : ∀ x, Below (k ++ [true]) x →
        (unera (fireEra N k (W.ofTree (.fork a b))) (k ++ [false])).era x = none := by
      intro x hx
      simp [unera, fireEra, INet.kids, W.childAt, hx.of_child.ne_self, hx.ne_sibling,
        hb x hx.of_child]
    have e : unera (unera (fireEra N k (W.ofTree (.fork a b))) (k ++ [false])) (k ++ [true])
        = unera N k := by
      apply Net.ext'
      · intro _; rfl
      · intro x
        by_cases e1 : x = k ++ [true]
        · subst e1; simp [unera, hb _ (below_child k true)]
        by_cases e0 : x = k ++ [false]
        · subst e0; simp [unera, hb _ (below_child k false)]
        simp [unera, fireEra, INet.kids, W.childAt, e0, e1]
      · rfl
    rw [← e]
    have := Steps.step hs ((iha _ _ h0 hb0).trans (ihb _ _ h1 hb1))
    simpa [Tree.size, Nat.add_right_comm] using this

/-! ## The shortcut: a duplicator with an erased output is a wire -/

/-- **The shortcut rule.** The duplicator `n`, whose `i`-th output feeds the
eraser `k`, is removed together with that eraser, and its input `u` is
connected directly to wherever its other output went. (Substitution is made
for both outputs; in a net in which `port n i` occurs only at the eraser, the
two readings agree.) -/
def short (N : Net) (n k : Name) (u : W) : Net := unera (supply N n u) k

/-- **The shortcut is reached by interactions.** A duplicator whose input is
the tree `t` and one of whose outputs is erased reaches the shortcut net in
exactly `2 · size t` interactions: `size t` to copy, `size t` to erase the
copy. -/
theorem short_run {N : Net} {n k : Name} {i : Bool} (t : Tree) (hn : N.dup n = some (W.ofTree t))
    (hk : N.era k = some (W.port n i)) (hF : Fresh N n) (hE : ∀ x, Below k x → N.era x = none) :
    Steps N (2 * Tree.size t) (short N n k (W.ofTree t)) := by
  have h1 := copy_run t N n hn hF
  have hk' : (supply N n (W.ofTree t)).era k = some (W.ofTree t) := by
    simp [INet.supply, hk, W.subst]
  have hE' : ∀ x, Below k x → (supply N n (W.ofTree t)).era x = none := by
    intro x hx; simp [INet.supply, hE x hx]
  have h2 := erase_run t _ k hk' hE'
  rw [Nat.two_mul]
  exact h1.trans h2

/-- **The shortcut is sound, given freshness.** For a net whose duplicators'
names form an antichain (`WF`), with a duplicator `n` on a tree `t` and an
eraser `k` on one of its outputs, if no agent below `k` is present and nothing
in the net refers to a duplicator below `n` (`Fresh N n`), then the shortcut
net reaches a normal form `F` in `c` interactions exactly when the original
net reaches `F` in `c + 2 · size t`. `Fresh` cannot be dropped here:
`valid_needed` is a net satisfying `WF` in which the shortcut changes the
normal form. `short_sound` derives `Fresh` from `Valid`. -/
theorem short_sound_fresh {N : Net} {n k : Name} {i : Bool} (t : Tree) (hN : WF N)
    (hn : N.dup n = some (W.ofTree t)) (hk : N.era k = some (W.port n i)) (hF : Fresh N n)
    (hE : ∀ x, Below k x → N.era x = none) {F : Net} (hFn : Normal F) (c : Nat) :
    Steps (short N n k (W.ofTree t)) c F ↔ Steps N (c + 2 * Tree.size t) F := by
  have hr := short_run t hn hk hF hE
  constructor
  · intro h
    rw [Nat.add_comm]
    exact hr.trans h
  · intro h
    have := (h.confluent hN hFn hr).2
    simpa using this

/-! ## Valid nets: no wire refers to a missing duplicator -/

/-- Every auxiliary port that occurs in the net names a duplicator that is
present. With `WF`, this rules out references to names that a duplicator
will create, which is what `Fresh` asks (`Valid.fresh`), and it is preserved
by interactions (`Step.valid`). -/
def Valid (N : Net) : Prop :=
  SFree (fun m => N.dup m = none) N.dup ∧ SFree (fun m => N.dup m = none) N.era ∧
    ∀ w ∈ N.out, w.Free (fun m => N.dup m = none)

theorem W.free_subst_gen {P Q : Name → Prop} {n : Name} {f : Bool → W}
    (hPQ : ∀ m, m ≠ n → Q m → P m) (hf : ∀ i, (f i).Free Q) :
    ∀ {w : W}, w.Free P → (w.subst n f).Free Q
  | .leaf, _ => trivial
  | .stem a, h => W.free_subst_gen hPQ hf (w := a) h
  | .fork a b, h => ⟨W.free_subst_gen hPQ hf (w := a) h.1, W.free_subst_gen hPQ hf (w := b) h.2⟩
  | .port m i, h => by
    simp only [W.subst]
    by_cases e : m = n
    · rw [ite_eq_left e]; exact hf i
    · rw [ite_eq_right e]; exact fun hq => h (hPQ m e hq)

theorem W.free_child {P : Name → Prop} {t w : W} {b : Bool} (ht : t.Free P)
    (h : t.child b = some w) : w.Free P := by
  cases t with
  | stem a =>
    cases b <;> simp only [W.child, Option.some.injEq, reduceCtorEq] at h
    subst h; exact ht
  | fork a c =>
    cases b <;> simp only [W.child, Option.some.injEq] at h
    · subst h; exact ht.1
    · subst h; exact ht.2
  | leaf => simp [W.child] at h
  | port _ _ => simp [W.child] at h

theorem Anti.below_none {S : Store} (h : Anti S) {k : Name} (hk : (S k).isSome) :
    ∀ x, Below k x → S x = none := by
  intro x ⟨b, r, hx⟩
  subst hx
  cases hS : S (k ++ b :: r) with
  | none => rfl
  | some _ => exact absurd (h k (b :: r) hk (by simp [hS])) (List.cons_ne_nil b r)

/-- **In a well-formed valid net every duplicator is fresh.** -/
theorem Valid.fresh {N : Net} {n : Name} (hN : WF N) (hV : Valid N) (hn : (N.dup n).isSome) :
    Fresh N n := by
  have h1 := hN.1.below_none hn
  exact ⟨h1, hV.1.mono h1, hV.2.1.mono h1, fun w hw => W.free_mono h1 (hV.2.2 w hw)⟩

theorem head_valid {N : Net} {n : Name} {t : W} (hn : N.dup n = some t) (ht : t.isCons = true)
    (i : Bool) : (t.head n i).Free (fun m => (fireDup N n t).dup m = none) := by
  cases t with
  | leaf => trivial
  | stem a =>
    simp [W.head, W.Free, fireDup, kids, W.childAt, W.child]
  | fork a b =>
    refine ⟨?_, ?_⟩ <;> simp [W.Free, fireDup, kids, W.childAt, W.child]
  | port _ _ => simp [W.isCons] at ht

/-- **Interactions preserve validity.** -/
theorem Step.valid {N N' : Net} (hV : Valid N) (h : Step N N') : Valid N' := by
  cases h with
  | @dup n t hn ht =>
    have hPQ : ∀ m, m ≠ n → (fireDup N n t).dup m = none → N.dup m = none := by
      intro m hm hq
      simp only [fireDup, kids, ite_eq_right hm, Option.map_eq_none_iff, Option.or_eq_none_iff] at hq
      exact hq.2
    have key : ∀ w : W, w.Free (fun m => N.dup m = none) →
        (sig n t w).Free (fun m => (fireDup N n t).dup m = none) :=
      fun w hw => W.free_subst_gen hPQ (head_valid hn ht) hw
    refine ⟨?_, ?_, ?_⟩
    · intro x w' hx
      simp only [fireDup, Option.map_eq_some_iff] at hx
      obtain ⟨w0, h0, rfl⟩ := hx
      apply key
      rcases kids_some h0 with ⟨b, hb⟩ | hS
      · exact W.free_child (hV.1 n t hn) hb
      · exact hV.1 x w0 hS
    · intro x w' hx
      simp only [fireDup, Option.map_eq_some_iff] at hx
      obtain ⟨w0, h0, rfl⟩ := hx
      exact key _ (hV.2.1 x w0 h0)
    · intro w' hw
      simp only [fireDup, List.mem_map] at hw
      obtain ⟨w0, h0, rfl⟩ := hw
      exact key _ (hV.2.2 w0 h0)
  | @era k t hk _ =>
    exact ⟨hV.1, SFree.kids hV.2.1 k (fun _ _ hb => W.free_child (hV.2.1 k t hk) hb), hV.2.2⟩

theorem Steps.valid {N N' : Net} {k : Nat} (hV : Valid N) (h : Steps N k N') : Valid N' := by
  induction h with
  | refl => exact hV
  | step h1 _ ih => exact ih (h1.valid hV)

/-- **The shortcut is sound.** For a well-formed (`WF`) valid (`Valid`) net
with a duplicator `n` on a tree `t` and an eraser `k` on one of its outputs,
the shortcut net reaches a normal form `F` in `c` interactions exactly when
the original net reaches `F` in `c + 2 · size t`. The normal form is the
same, and the shortcut saves exactly `2 · size t` interactions. `Valid`
cannot be dropped (`valid_needed`). -/
theorem short_sound {N : Net} {n k : Name} {i : Bool} (t : Tree) (hN : WF N) (hV : Valid N)
    (hn : N.dup n = some (W.ofTree t)) (hk : N.era k = some (W.port n i)) {F : Net}
    (hFn : Normal F) (c : Nat) :
    Steps (short N n k (W.ofTree t)) c F ↔ Steps N (c + 2 * Tree.size t) F :=
  short_sound_fresh t hN hn hk (hV.fresh hN (by simp [hn])) (hN.2.below_none (by simp [hk]))
    hFn c

/-! ## Copying, routing and erasing one tree -/

/-- A duplicator named `[]` on the tree `t`, both outputs free. -/
def copyNet (t : Tree) : Net where
  dup := fun x => if x = [] then some (W.ofTree t) else none
  era := fun _ => none
  out := [W.port [] false, W.port [] true]

/-- A duplicator on `t` whose second output feeds an eraser: a routing copy. -/
def routeNet (t : Tree) : Net where
  dup := fun x => if x = [] then some (W.ofTree t) else none
  era := fun x => if x = [] then some (W.port [] true) else none
  out := [W.port [] false]

/-- An eraser on `t`. -/
def eraseNet (t : Tree) : Net where
  dup := fun _ => none
  era := fun x => if x = [] then some (W.ofTree t) else none
  out := []

/-- A net without agents: each output port is connected by a wire to a tree. -/
def done (ws : List W) : Net where
  dup := fun _ => none
  era := fun _ => none
  out := ws

theorem done_normal (ws : List W) : Normal (done ws) := by
  intro N' h
  cases h with
  | dup hn _ => simp [done] at hn
  | era hn _ => simp [done] at hn

theorem anti_root (w : W) : Anti (fun x => if x = [] then some w else none) := by
  intro n r h1 h2
  have e : n = [] := by
    by_cases h : n = []
    · exact h
    · simp [h] at h1
  subst e
  by_cases h : r = []
  · exact h
  · simp [h] at h2

theorem anti_none : Anti (fun _ => none) := by
  intro n r h
  simp at h

theorem below_root_ne {x : Name} (h : Below [] x) : x ≠ [] := h.ne_self

theorem port_root_free (i : Bool) : (W.port [] i).Free (Below []) := fun h => h.ne_self rfl

theorem sfree_root (P : Name → Prop) {w : W} (hw : w.Free P) :
    SFree P (fun x => if x = [] then some w else none) := by
  intro x v h
  by_cases e : x = []
  · simp [e] at h; subst h; exact hw
  · simp [e] at h

theorem copyNet_wf (t : Tree) : WF (copyNet t) := ⟨anti_root _, anti_none⟩
theorem routeNet_wf (t : Tree) : WF (routeNet t) := ⟨anti_root _, anti_root _⟩
theorem eraseNet_wf (t : Tree) : WF (eraseNet t) := ⟨anti_none, anti_root _⟩

theorem copyNet_valid (t : Tree) : Valid (copyNet t) := by
  refine ⟨sfree_root _ (W.free_ofTree _ _), fun _ _ h => by simp [copyNet] at h, ?_⟩
  intro w hw
  simp only [copyNet, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl <;> simp [W.Free, copyNet]

theorem routeNet_valid (t : Tree) : Valid (routeNet t) := by
  refine ⟨sfree_root _ (W.free_ofTree _ _), sfree_root _ (by simp [W.Free, routeNet]), ?_⟩
  intro w hw
  simp only [routeNet, List.mem_cons, List.mem_nil_iff, or_false] at hw
  subst hw
  simp [W.Free, routeNet]

theorem copyNet_fresh (t : Tree) : Fresh (copyNet t) [] := by
  refine ⟨fun x hx => by simp [copyNet, below_root_ne hx], sfree_root _ (W.free_ofTree _ _),
    fun _ _ h => by simp [copyNet] at h, ?_⟩
  intro w hw
  simp only [copyNet, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl <;> exact port_root_free _

theorem routeNet_fresh (t : Tree) : Fresh (routeNet t) [] := by
  refine ⟨fun x hx => by simp [routeNet, below_root_ne hx], sfree_root _ (W.free_ofTree _ _),
    sfree_root _ (port_root_free _), ?_⟩
  intro w hw
  simp only [routeNet, List.mem_cons, List.mem_nil_iff, or_false] at hw
  subst hw
  exact port_root_free _

/-- **Copying a tree of size `s` takes `s` interactions and yields two copies.** -/
theorem copy_tree (t : Tree) :
    Steps (copyNet t) (Tree.size t) (done [W.ofTree t, W.ofTree t]) := by
  have h := copy_run t (copyNet t) [] (by simp [copyNet]) (copyNet_fresh t)
  have e : supply (copyNet t) [] (W.ofTree t) = done [W.ofTree t, W.ofTree t] := by
    apply Net.ext'
    · intro x; by_cases hx : x = [] <;> simp [INet.supply, copyNet, done, hx]
    · intro x; simp [INet.supply, copyNet, done]
    · simp [INet.supply, copyNet, done, W.subst]
  rwa [e] at h

/-- **Whatever the order of the interactions**, copying a tree of size `s`
ends with the two copies after exactly `s` interactions, and no reduction is
longer. -/
theorem copy_tree_unique (t : Tree) {k : Nat} {F : Net} (h : Steps (copyNet t) k F) :
    k ≤ Tree.size t ∧ (Normal F → k = Tree.size t ∧ F = done [W.ofTree t, W.ofTree t]) :=
  ⟨((copy_tree t).confluent (copyNet_wf t) (done_normal _) h).1,
    fun hF => (copy_tree t).unique (copyNet_wf t) (done_normal _) h hF⟩

/-- Erasing a tree of size `s` takes `s` interactions. -/
theorem erase_tree (t : Tree) : Steps (eraseNet t) (Tree.size t) (done []) := by
  have h := erase_run t (eraseNet t) [] (by simp [eraseNet])
    (fun x hx => by simp [eraseNet, below_root_ne hx])
  have e : unera (eraseNet t) [] = done [] := by
    apply Net.ext'
    · intro _; rfl
    · intro x; by_cases hx : x = [] <;> simp [unera, eraseNet, done, hx]
    · rfl
  rwa [e] at h

/-- **The shortcut turns a routing copy into a wire**: a duplicator on `t` with
one output erased becomes the net that connects `t` to the other output. -/
theorem routeNet_short (t : Tree) : short (routeNet t) [] [] (W.ofTree t) = done [W.ofTree t] := by
  apply Net.ext'
  · intro x; by_cases hx : x = [] <;> simp [short, unera, INet.supply, routeNet, done, hx]
  · intro x; by_cases hx : x = [] <;> simp [short, unera, INet.supply, routeNet, done, hx]
  · simp [short, unera, INet.supply, routeNet, done, W.subst]

/-- **A duplicator with an erased output reduces to a wire.** Without the
shortcut, a routing copy of a tree of size `s` takes `2 · s` interactions and
ends with the tree on the other output, whatever the order; with the shortcut
it takes none. -/
theorem route_tree (t : Tree) :
    Steps (routeNet t) (2 * Tree.size t) (done [W.ofTree t]) ∧
    (∀ k F, Steps (routeNet t) k F → Normal F → k = 2 * Tree.size t ∧ F = done [W.ofTree t]) := by
  have h := short_run (i := true) t (N := routeNet t) (n := []) (k := []) (by simp [routeNet])
    (by simp [routeNet]) (routeNet_fresh t) (fun x hx => by simp [routeNet, below_root_ne hx])
  rw [routeNet_short] at h
  exact ⟨h, fun k F hk hF => h.unique (routeNet_wf t) (done_normal _) hk hF⟩

/-! ## The duplication cost of `EvalW`, counted in interactions -/

/-- `c` is the length of a complete reduction of a duplicator on `z` whose two
outputs are used. -/
def CopyCost (z : Tree) (c : Nat) : Prop := ∃ F, Steps (copyNet z) c F ∧ Normal F

/-- `c` is the length of a complete reduction of a duplicator on `z` with one
output erased, after the shortcut. -/
def RouteCost (z : Tree) (c : Nat) : Prop :=
  ∃ F, Steps (short (routeNet z) [] [] (W.ofTree z)) c F ∧ Normal F

theorem copyCost_iff (z : Tree) (c : Nat) : CopyCost z c ↔ c = Tree.size z := by
  constructor
  · rintro ⟨F, h, hF⟩
    exact ((copy_tree z).unique (copyNet_wf z) (done_normal _) h hF).1
  · rintro rfl
    exact ⟨_, copy_tree z, done_normal _⟩

theorem routeCost_iff (z : Tree) (c : Nat) : RouteCost z c ↔ c = 0 := by
  rw [RouteCost, routeNet_short]
  constructor
  · rintro ⟨F, h, _⟩
    exact (h.of_normal (done_normal _)).1
  · rintro rfl
    exact ⟨_, .refl _, done_normal _⟩

/-- Without the shortcut, a routing copy costs twice the size of the value. -/
theorem routeCost_unshortened (z : Tree) (c : Nat) :
    (∃ F, Steps (routeNet z) c F ∧ Normal F) ↔ c = 2 * Tree.size z := by
  constructor
  · rintro ⟨F, h, hF⟩
    exact ((route_tree z).2 c F h hF).1
  · rintro rfl
    exact ⟨_, (route_tree z).1, done_normal _⟩

/-- Evaluation that charges each essential copy of a value `z` (an S step
neither of whose branches ignores `z`) the number of interactions of a
complete reduction of a duplicator on `z`, and each routing copy (one branch
ignores `z`) the number of interactions of a complete reduction of a
duplicator on `z` with an erased output once the shortcut has been applied.
By `Steps.unique` each of these numbers is the same for every complete
reduction (`copyCost_iff`, `routeCost_iff`). -/
inductive EvalI : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalI .leaf z (.stem z) 0
  | stem (u z) : EvalI (.stem u) z (.fork u z) 0
  | k (y z) : EvalI (.fork .leaf y) z y 0
  | s {x y z xz yz r n1 n2 n3 c} : ¬ Tree.Ignores x → ¬ Tree.Ignores y → CopyCost z c →
      EvalI x z xz n1 → EvalI y z yz n2 → EvalI xz yz r n3 →
      EvalI (.fork (.stem x) y) z r (n1 + n2 + n3 + c)
  | sr {x y z xz yz r n1 n2 n3 c} : Tree.Ignores x ∨ Tree.Ignores y → RouteCost z c →
      EvalI x z xz n1 → EvalI y z yz n2 → EvalI xz yz r n3 →
      EvalI (.fork (.stem x) y) z r (n1 + n2 + n3 + c)
  | tleaf (w x y) : EvalI (.fork (.fork w x) y) .leaf w 0
  | tstem {w x y u r n} : EvalI x u r n → EvalI (.fork (.fork w x) y) (.stem u) r n
  | tfork {w x y u v yu r n1 n2} :
      EvalI y u yu n1 → EvalI yu v r n2 → EvalI (.fork (.fork w x) y) (.fork u v) r (n1 + n2)

/-- **`EvalW` counts interactions.** The duplication cost charged by `EvalW`
is exactly the number of interactions of the duplicators of its essential
copies, with routing copies shortcut to wires, which cost none. With
`EvalI.det`, that number is determined by the two trees. -/
theorem evalI_iff_evalW {a b r : Tree} {n : Nat} : EvalI a b r n ↔ Tree.EvalW a b r n := by
  constructor
  · intro h
    induction h with
    | leaf z => exact .leaf z
    | stem u z => exact .stem u z
    | k y z => exact .k y z
    | @s x y z xz yz r n1 n2 n3 c hx hy hc _ _ _ ih1 ih2 ih3 =>
      rw [(copyCost_iff z c).1 hc]; exact .s hx hy ih1 ih2 ih3
    | @sr x y z xz yz r n1 n2 n3 c hig hc _ _ _ ih1 ih2 ih3 =>
      rw [(routeCost_iff z c).1 hc, Nat.add_zero]; exact .sr hig ih1 ih2 ih3
    | tleaf w x y => exact .tleaf w x y
    | tstem _ ih => exact .tstem ih
    | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2
  · intro h
    induction h with
    | leaf z => exact .leaf z
    | stem u z => exact .stem u z
    | k y z => exact .k y z
    | @s x y z _ _ _ _ _ _ hx hy _ _ _ ih1 ih2 ih3 =>
      exact .s hx hy ((copyCost_iff z _).2 rfl) ih1 ih2 ih3
    | @sr x y z _ _ _ _ _ _ hig _ _ _ ih1 ih2 ih3 =>
      have := EvalI.sr hig ((routeCost_iff z 0).2 rfl) ih1 ih2 ih3
      rwa [Nat.add_zero] at this
    | tleaf w x y => exact .tleaf w x y
    | tstem _ ih => exact .tstem ih
    | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **The interaction count is determined**: the result and the count are
functions of the two trees. -/
theorem EvalI.det {a b r r' : Tree} {n n' : Nat} (h : EvalI a b r n) (h' : EvalI a b r' n') :
    r = r' ∧ n = n' :=
  (evalI_iff_evalW.1 h).det (evalI_iff_evalW.1 h')

/-- Every strict evaluation has an interaction count. -/
theorem EvalI.of_eval {a b r : Tree} (h : Tree.Eval a b r) : ∃ n, EvalI a b r n := by
  obtain ⟨n, hn⟩ := h.evalW
  exact ⟨n, evalI_iff_evalW.2 hn⟩

/-- **A binder of grade at most 1 compiles to a closure whose duplicators cost
no interactions** beyond those of its body: its interaction count is exactly
its body's duplication cost. -/
theorem graded_netcost {Γ : List Tree.Usage.UTy} {b : Tree.Usage.Tm} {q : Tree.Usage.Gr}
    {A B : Tree.Usage.UTy} {U : Nat → Tree.Usage.Gr}
    (h : Tree.Usage.UTyped Γ (.lam b) (.arr q A B) U) (hq : q ≤ Tree.Usage.Gr.one)
    {ρ : Nat → Tree} {v r : Tree} {n : Nat}
    (hb : Tree.Expr.EvW (Tree.Expr.ext ρ v) (Tree.Usage.body b) r n) :
    EvalI (Tree.Expr.lamA ρ (Tree.Usage.body b)) v r n :=
  evalI_iff_evalW.2 (Tree.Usage.graded_dupcost h hq hb)

/-! ## Small nets, checked by the kernel -/

theorem normal_of_empty {N : Net} (h1 : ∀ x, N.dup x = none) (h2 : ∀ x, N.era x = none) :
    Normal N := by
  intro N' h
  cases h with
  | dup hn _ => rw [h1] at hn; cases hn
  | era hn _ => rw [h2] at hn; cases hn

/-- `△ △ (△ △)`, of size 4. -/
def ex4 : Tree := .fork .leaf (.stem .leaf)

/-- Copying `ex4`, children left to right. -/
def exRunA : Net :=
  fireDup (fireDup (fireDup (fireDup (copyNet ex4) [] (W.ofTree ex4)) [false] .leaf)
    [true] (.stem .leaf)) [true, false] .leaf

/-- Copying `ex4`, the right child first. -/
def exRunB : Net :=
  fireDup (fireDup (fireDup (fireDup (copyNet ex4) [] (W.ofTree ex4)) [true] (.stem .leaf))
    [true, false] .leaf) [false] .leaf

example : Steps (copyNet ex4) 4 exRunA :=
  .step (.dup (by decide) rfl) (.step (.dup (by decide) rfl) (.step (.dup (by decide) rfl)
    (.step (.dup (by decide) rfl) (.refl _))))

example : Steps (copyNet ex4) 4 exRunB :=
  .step (.dup (by decide) rfl) (.step (.dup (by decide) rfl) (.step (.dup (by decide) rfl)
    (.step (.dup (by decide) rfl) (.refl _))))

example : exRunA.out = [W.ofTree ex4, W.ofTree ex4] ∧ exRunB.out = exRunA.out := by decide

example : Tree.size ex4 = 4 := by decide

/-- A routing copy of `△ △`: two interactions to copy, two to erase. -/
def exRoute : Net :=
  fireEra (fireDup (fireEra (fireDup (routeNet (.stem .leaf)) [] (.stem .leaf)) []
    (.stem (.port [false] true))) [false] .leaf) [false] .leaf

example : Steps (routeNet (.stem .leaf)) 4 exRoute :=
  .step (.dup (by decide) rfl) (.step (.era (by decide) rfl) (.step (.dup (by decide) rfl)
    (.step (.era (by decide) rfl) (.refl _))))

example : exRoute.out = [W.ofTree (.stem .leaf)] := by decide

/-- A net that breaks the antichain condition: the duplicator `[false]` has
the name that `[]` gives its first child. -/
def clash : Net where
  dup := fun x =>
    if x = [] then some (.fork .leaf .leaf) else if x = [false] then some (.stem .leaf) else none
  era := fun _ => none
  out := [.port [] false, .port [] true, .port [false] false, .port [false] true]

def clashF : Net :=
  fireDup (fireDup (fireDup clash [] (.fork .leaf .leaf)) [false] .leaf) [true] .leaf

def clashG : Net :=
  fireDup (fireDup (fireDup (fireDup (fireDup clash [false] (.stem .leaf)) [false, false] .leaf)
    [] (.fork .leaf .leaf)) [false] .leaf) [true] .leaf

/-- **The antichain condition cannot be dropped.** Without it, two orders of
interaction reach different normal forms, in different numbers of
interactions. -/
theorem wf_needed : ¬ WF clash ∧ Steps clash 3 clashF ∧ Steps clash 5 clashG ∧
    Normal clashF ∧ Normal clashG ∧ clashF.out ≠ clashG.out := by
  refine ⟨fun h => ?_, ?_, ?_, ?_, ?_, by decide⟩
  · have := h.1 [] [false] (by decide) (by decide)
    simp at this
  · exact .step (.dup (by decide) rfl) (.step (.dup (by decide) rfl) (.step (.dup (by decide) rfl)
      (.refl _)))
  · exact .step (.dup (by decide) rfl) (.step (.dup (by decide) rfl) (.step (.dup (by decide) rfl)
      (.step (.dup (by decide) rfl) (.step (.dup (by decide) rfl) (.refl _)))))
  · refine normal_of_empty (fun x => ?_) (fun _ => rfl)
    by_cases h0 : x = [] <;> by_cases h1 : x = [false] <;> by_cases h2 : x = [true] <;>
      simp [clashF, clash, fireDup, kids, W.childAt, W.child, h0, h1, h2]
  · refine normal_of_empty (fun x => ?_) (fun _ => rfl)
    by_cases h0 : x = [] <;> by_cases h1 : x = [false] <;> by_cases h2 : x = [true] <;>
      by_cases h3 : x = [false, false] <;>
      simp [clashG, clash, fireDup, kids, W.childAt, W.child, h0, h1, h2, h3]

/-- A routing S step: `S (K △) (K △)` on `△`. Its duplicator is shortcut and
costs no interaction; the cost is determined, so no count of one is possible. -/
theorem evalI_routing :
    EvalI (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf .leaf)) .leaf (.stem .leaf) 0 ∧
    ¬ EvalI (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf .leaf)) .leaf (.stem .leaf) 1 := by
  have h0 : EvalI (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf .leaf)) .leaf (.stem .leaf) 0 :=
    .sr (.inl Tree.ignores_kleaf) ((routeCost_iff _ 0).2 rfl) (.k _ _) (.k _ _) (.leaf _)
  refine ⟨h0, fun h => ?_⟩
  cases (EvalI.det h h0).2

/-- A well-formed net with a reference to a name its duplicator will create:
`dup [] = △ △`, an eraser on output `true` of `[]`, and the free output wired
to output `false` of the not yet existing `[false]`. (The example is due to
the audit of this module.) -/
def dangling : Net where
  dup := fun x => if x = [] then some (.stem .leaf) else none
  era := fun x => if x = [] then some (.port [] true) else none
  out := [.port [false] false]

def dangling4 : Net :=
  fireEra (fireEra (fireDup (fireDup dangling [] (.stem .leaf)) [false] .leaf) [] (.stem .leaf))
    [false] .leaf

theorem dangling4_done : dangling4 = done [.leaf] := by
  apply Net.ext'
  · intro x
    simp [dangling4, dangling, fireDup, fireEra, kids, sig, W.childAt, W.child, W.subst, W.head,
      done]
    exact fun h1 h2 => ⟨h1, h2⟩
  · intro x
    simp [dangling4, dangling, fireDup, fireEra, kids, sig, W.childAt, W.child, W.subst, W.head,
      done]
    exact fun h1 h2 => ⟨h1, h2⟩
  · decide

theorem dangling_short : short dangling [] [] (W.ofTree (.stem .leaf)) = done [.port [false] false] := by
  apply Net.ext'
  · intro x
    simp [short, unera, supply, dangling, done]
  · intro x
    simp [short, unera, supply, dangling, done]
  · decide

/-- **`Valid` cannot be dropped from `short_sound`.** The net `dangling` is
well-formed but not valid; it reaches the normal form `done [△]` in four
interactions, while its shortcut is already the different normal form in
which the output refers to the missing duplicator `[false]`. -/
theorem valid_needed : WF dangling ∧ ¬ Valid dangling ∧
    Steps dangling 4 (done [.leaf]) ∧
    short dangling [] [] (W.ofTree (.stem .leaf)) = done [.port [false] false] ∧
    (done [W.leaf]).out ≠ (done [W.port [false] false]).out := by
  refine ⟨⟨anti_root _, anti_root _⟩, fun h => ?_, ?_, dangling_short, by decide⟩
  · have := h.2.2 (.port [false] false) (by simp [dangling])
    exact this (by simp [dangling])
  · rw [← dangling4_done]
    apply Steps.step (Step.dup (n := []) (t := .stem .leaf) (by rfl) rfl)
    apply Steps.step (Step.dup (n := [false]) (t := .leaf) (by decide) rfl)
    apply Steps.step (Step.era (n := []) (t := .stem .leaf) (by decide) rfl)
    exact Steps.step (Step.era (n := [false]) (t := .leaf) (by decide) rfl) (.refl _)

end INet
end TreeCalculus

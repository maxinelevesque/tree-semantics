/-
# Constructor and application circuits over arbitrary signatures

`CircuitShape` and `Circuit` combine generic constructor regions with
application cells. **`CircuitShape.frame_change`** frames an entire circuit
through an unrelated exact replacement. `ApplyAt` specifies a local
application run with exact length, and `Plan` assembles finitely many such
local obligations without assuming any particular source calculus.

Not proved here. A `Plan` contains its application proofs as explicit data;
no strict source evaluator automatically yields one here. Circuit execution
is in `IxRegionCircuitEval`.
-/
import TreeCalculus.IxRegionCopyFork

namespace TreeCalculus.Ix.Region

variable {S : Signature}

/-- An application consumer with argument and result auxiliary ports. -/
structure Application (C : Constructors S) where
  kind : S.Kind
  arity : S.arity kind = 2
  ne_leaf : kind ≠ C.leaf
  ne_stem : kind ≠ C.stem
  ne_fork : kind ≠ C.fork

variable {C : Constructors S} {A : Application C}

/-- A value/application circuit attached by its result port. -/
inductive CircuitShape (C : Constructors S) (A : Application C) (N : Net S) : Port → TC.Tm → List Name → Prop where
  | value {q t ns} : RegionShape C N q t ns → CircuitShape C A N q (.value t) ns
  | app {q a m n fs xs} : N.wire q = some (.auxiliary a 1) →
      N.agents a = some A.kind → CircuitShape C A N (.principal a) m fs →
      CircuitShape C A N (.auxiliary a 0) n xs →
      CircuitShape C A N q (.app m n) (a :: (fs ++ xs))

/-- A linear circuit with its result attachment outside its own agents. -/
structure Circuit (C : Constructors S) (A : Application C) (N : Net S) (q : Port) (m : TC.Tm) (ns : List Name) : Prop where
  shape : CircuitShape C A N q m ns
  distinct : ns.Nodup
  external : ∀ c ∈ ns, q.owner ≠ some c

/-- All listed circuit agents are present. -/
theorem CircuitShape.present {N : Net S} {q m ns}
    (h : CircuitShape C A N q m ns) : ∀ c ∈ ns, (N.agents c).isSome := by
  induction h with
  | value h =>
    intro c hm
    obtain ⟨k, hk, _⟩ := h.kinds c hm
    rw [hk]; rfl
  | @app q a m n fs xs hq ha hf hx ihf ihx =>
    intro c hm
    rcases List.mem_cons.mp hm with he | hm
    · subst c; rw [ha]; rfl
    · rcases List.mem_append.mp hm with hm | hm
      · exact ihf c hm
      · exact ihx c hm

/-- Entire circuits frame through local changes outside their listed agents. -/
theorem CircuitShape.frame_change {N G : Net S} {q m ns bs as}
    (h : CircuitShape C A N q m ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs) (hq : ∀ c ∈ bs, q.owner ≠ some c) :
    CircuitShape C A G q m ns := by
  induction h with
  | value h => exact .value (h.frame_change hc hn hq)
  | @app q a m n fs xs hwire ha hf hx ihf ihx =>
    have han := hn a (by simp)
    have away : ∀ c ∈ bs, (Port.principal a).owner ≠ some c := by
      intro c hm he
      exact han ((Option.some.inj he) ▸ hm)
    exact .app (hc.wires _ _ hwire hq away) (hc.preserve_agent ha han)
      (ihf (fun c hm => hn c (by simp [hm])) away)
      (ihx (fun c hm => hn c (by simp [hm])) away)

/-- Contextual application simulation with a specified interaction count. -/
def ApplyAt (A : Application C) (T : Table S) (f x v : Tree) (n : Nat) : Prop :=
  ∀ (N : Net S) (a : Name) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some A.kind →
    Region C N (.principal a) f fs → Region C N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) →
    ∃ G vs, Steps T N n G ∧ Region C G q v vs ∧ LocalChange N G (a :: (fs ++ xs)) vs

/-- A finite circuit plan supplies exactly the application lemmas it uses. -/
inductive Plan (A : Application C) (T : Table S) : TC.Tm → Tree → Nat → Prop where
  | value (t : Tree) : Plan A T (.value t) t 0
  | app {m n f x v nf nx na} : Plan A T m f nf → Plan A T n x nx →
      ApplyAt A T f x v na → Plan A T (.app m n) v (nf + nx + na)

/-- Identity replacement for a support of present agents. -/
theorem LocalChange.refl (N : Net S) (ns : List Name)
    (hp : ∀ c ∈ ns, (N.agents c).isSome) : LocalChange N N ns ns := by
  constructor
  · intro c hm hn; exact False.elim (hn hm)
  · exact hp
  · intro c hm hn; exact False.elim (hn hm)
  · intro _ _ _; rfl
  · intro _ _ h _ _; exact h
  · rfl
  · rfl

end TreeCalculus.Ix.Region

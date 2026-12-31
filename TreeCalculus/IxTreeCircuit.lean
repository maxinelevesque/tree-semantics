/-
# Local evaluation of application circuits

`CircuitShape` describes a tree of value regions and application cells in an
arbitrary containing net. **`CircuitShape.frame_change`** frames the whole
circuit through an unrelated local replacement. `Circuit` adds distinctness
and an external output; `EvalPlan` records supplied local application proofs.

Not proved here. Circuit framing is not evaluation simulation. `EvalPlan`
requires its application proofs explicitly; no general eager soundness is
postulated by this representation.
-/
import TreeCalculus.IxTreeDispatch
import TreeCalculus.IxTreeCopyFork

namespace TreeCalculus.Ix.TC

/-- A value/application circuit attached by its result port. -/
inductive CircuitShape (N : Net treeSig) : Port → Tm → List Name → Prop where
  | value {q t ns} : RegionShape N q t ns → CircuitShape N q (.value t) ns
  | app {q a m n fs xs} : N.wire q = some (.auxiliary a 1) →
      N.agents a = some .A → CircuitShape N (.principal a) m fs →
      CircuitShape N (.auxiliary a 0) n xs →
      CircuitShape N q (.app m n) (a :: (fs ++ xs))

/-- A linear circuit with its result attachment outside its own agents. -/
structure Circuit (N : Net treeSig) (q : Port) (m : Tm) (ns : List Name) : Prop where
  shape : CircuitShape N q m ns
  distinct : ns.Nodup
  external : ∀ c ∈ ns, q.owner ≠ some c

/-- All listed circuit agents are present. -/
theorem CircuitShape.present {N : Net treeSig} {q m ns}
    (h : CircuitShape N q m ns) : ∀ c ∈ ns, (N.agents c).isSome := by
  induction h with
  | value h =>
    intro c hm
    obtain ⟨k, hk, _⟩ := h.producers c hm
    rw [hk]; rfl
  | @app q a m n fs xs hq ha hf hx ihf ihx =>
    intro c hm
    rcases List.mem_cons.mp hm with he | hm
    · subst c; rw [ha]; rfl
    · rcases List.mem_append.mp hm with hm | hm
      · exact ihf c hm
      · exact ihx c hm

/-- Entire circuits frame through local changes outside their listed agents. -/
theorem CircuitShape.frame_change {N G : Net treeSig} {q m ns bs as}
    (h : CircuitShape N q m ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs) (hq : ∀ c ∈ bs, q.owner ≠ some c) :
    CircuitShape G q m ns := by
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

/-- A finite evaluation plan supplies the local tree-application proof at
exactly the nodes where the circuit evaluator will need it. -/
inductive EvalPlan : Tm → Tree → Prop where
  | value (t : Tree) : EvalPlan (.value t) t
  | app {m n f x v} : EvalPlan m f → EvalPlan n x → ApplyAt f x v →
      EvalPlan (.app m n) v

/-- Identity replacement for a support of present agents. -/
theorem LocalChange.refl (N : Net treeSig) (ns : List Name)
    (hp : ∀ c ∈ ns, (N.agents c).isSome) : LocalChange N N ns ns := by
  constructor
  · intro c hm hn; exact False.elim (hn hm)
  · exact hp
  · intro c hm hn; exact False.elim (hn hm)
  · intro _ _ _; rfl
  · intro _ _ h _ _; exact h
  · rfl
  · rfl

end TreeCalculus.Ix.TC

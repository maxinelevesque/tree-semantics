/-
# Application by finishing eager interaction nets

**`netApp f x v`** means that the eager compilation of the two trees has a
finite run to a normal net with the exact, garbage-free output `v`.
**`netApp_iff_eval`** identifies this relation with strict `Tree.Eval`, using
eager soundness and the frozen adequacy theorem. **`netApp_det`** gives
single-valued application. **`finishing_independent`** identifies both the
named final net and the length of any two finishing runs; **`prefix_extends`**
extends every prefix to a witnessed output. **`netApp_iff_readback`** gives
the equivalent presentation by final normality and sufficiently fueled readback.

Not proved here. The carrier consists of trees, with application implemented
by their eager compiled nets. Arbitrary nets, quotients by graph isomorphism,
lazy application, and observational full abstraction are not treated.
-/
import TreeCalculus.IxTreeAdequate

namespace TreeCalculus.AsmGen.Net

/-- Partial application implemented by a finite, finishing eager net run. -/
def netApp (f x v : Tree) : Prop :=
  ∃ n G, Ix.Steps Ix.TC.eagerTable (Ix.TC.compile f x) n G ∧
    Ix.Normal Ix.TC.eagerTable G ∧ Ix.TC.Output G v

/-- Eager net application is precisely strict tree application. -/
theorem netApp_iff_eval (f x v : Tree) : netApp f x v ↔ Tree.Eval f x v := by
  constructor
  · rintro ⟨_, _, hs, _, ho⟩
    exact Ix.TC.Adequate.adequate hs ho
  · intro he
    obtain ⟨n, G, hs, hn, ho, _⟩ := Ix.TC.eager_sound he
    exact ⟨n, G, hs, hn, ho⟩

/-- Extensional equality of the application relations, for transporting PCAs. -/
theorem netApp_eq_eval : netApp = Tree.Eval :=
  funext fun f => funext fun x => funext fun v => propext (netApp_iff_eval f x v)

/-- The output tree is independent of the witnessing net run. -/
theorem netApp_det {f x v w : Tree} (hv : netApp f x v) (hw : netApp f x w) : v = w :=
  Tree.Eval.det ((netApp_iff_eval f x v).mp hv) ((netApp_iff_eval f x w).mp hw)

/-- Bare finishing runs have equal lengths and equal literal named final nets. -/
theorem finishing_independent {f x : Tree} {G H : Ix.Net Ix.TC.treeSig} {n k : Nat}
    (hs : Ix.Steps Ix.TC.eagerTable (Ix.TC.compile f x) n G)
    (hn : Ix.Normal Ix.TC.eagerTable G)
    (ht : Ix.Steps Ix.TC.eagerTable (Ix.TC.compile f x) k H)
    (hm : Ix.Normal Ix.TC.eagerTable H) : k = n ∧ H = G :=
  Ix.TC.eager_unique (Ix.TC.compile_wf f x) hs hn ht hm

/-- Every prefix extends to any witnessed output in exactly the remaining steps. -/
theorem prefix_extends {f x v : Tree} {G C : Ix.Net Ix.TC.treeSig} {n k : Nat}
    (hs : Ix.Steps Ix.TC.eagerTable (Ix.TC.compile f x) n G) (ho : Ix.TC.Output G v)
    (ht : Ix.Steps Ix.TC.eagerTable (Ix.TC.compile f x) k C) :
    k ≤ n ∧ Ix.Steps Ix.TC.eagerTable C (n - k) G :=
  Ix.TC.finishing_run_bound hs ho ht

/-- Normality and readback at every sufficient fuel give the same application.
The universal fuel clause avoids assuming that a normal net is garbage-free;
that fact for reachable compiled nets comes from adequacy. -/
theorem netApp_iff_readback (f x v : Tree) :
    netApp f x v ↔ ∃ n G,
      Ix.Steps Ix.TC.eagerTable (Ix.TC.compile f x) n G ∧
      Ix.Normal Ix.TC.eagerTable G ∧
      ∀ fuel, Ix.TC.treeDepth v < fuel → Ix.TC.readback G fuel (.free 0) = some v := by
  constructor
  · rintro ⟨n, G, hs, hn, ho⟩
    exact ⟨n, G, hs, hn, fun fuel hf => Ix.TC.output_readback ho fuel hf⟩
  · rintro ⟨n, G, hs, hn, hr⟩
    obtain ⟨w, he, ho⟩ := Ix.TC.Adequate.normal_output hs hn
    have hv := hr (max (Ix.TC.treeDepth v) (Ix.TC.treeDepth w) + 1) (by omega)
    have hw := Ix.TC.output_readback ho
      (max (Ix.TC.treeDepth v) (Ix.TC.treeDepth w) + 1) (by omega)
    have hvw : v = w := Option.some.inj (hv.symm.trans hw)
    exact (netApp_iff_eval f x v).mpr (hvw.symm ▸ he)

end TreeCalculus.AsmGen.Net

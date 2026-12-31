/-
# Constructor-root potential from complete application keys

The strict application semantics allocates a constructor root only at a
leaf or stem head. Each such root is a function of the complete application
pair. Consequently a finite cover of *all* compiled applications also bounds
new output roots. This counts a finite subterm graph, not expanded Tree.size
or time for implementing lookup, allocation, or serialization.

**`rps14Trace_root_cover`** bounds fresh output roots by a complete compiled
application-pair cover. **`rps14Module_MaxPoly`** supplies the resulting
normal-size polynomial root bound for every accepted tier/component,
separating inherited normal/safe subterms and fixed compiled-code roots.

Not proved here. The finite subterm family is a graph potential, rather
than a concrete heap implementation or an algorithm for efficient root
identities, allocation, hashing, equality or serialization. The hierarchy
has one original normal root per activation; arbitrary multiple-normal-
coordinate descent is outside its current scope.
-/
import TreeCalculus.ReflPolyShareRamifiedPotential
import TreeCalculus.ReflPolyShareRamifiedTiers

namespace TreeCalculus
namespace Tree

theorem rps14RootCover_stem {u : Tree} {B : List Tree}
    (hroot : .stem u ∈ B) (hu : rps14RootCover u B) : rps14RootCover (.stem u) B := by
  intro q hq
  rcases List.mem_cons.1 hq with hq | hq
  · simpa only [hq] using hroot
  · exact hu q hq

theorem rps14RootCover_fork {u v : Tree} {B : List Tree}
    (hroot : .fork u v ∈ B) (hu : rps14RootCover u B) (hv : rps14RootCover v B) :
    rps14RootCover (.fork u v) B := by
  intro q hq
  rcases List.mem_cons.1 hq with hq | hq
  · simpa only [hq] using hroot
  · rcases List.mem_append.1 hq with hq | hq
    · exact hu q hq
    · exact hv q hq

theorem rps14RootCover_stem_child {u : Tree} {B : List Tree}
    (h : rps14RootCover (.stem u) B) : rps14RootCover u B :=
  fun q hq => h q (rps14Subterms_stem hq)

theorem rps14RootCover_fork_left {u v : Tree} {B : List Tree}
    (h : rps14RootCover (.fork u v) B) : rps14RootCover u B :=
  fun q hq => h q (rps14Subterms_fork_left hq)

theorem rps14RootCover_fork_right {u v : Tree} {B : List Tree}
    (h : rps14RootCover (.fork u v) B) : rps14RootCover v B :=
  fun q hq => h q (rps14Subterms_fork_right hq)

/-- A complete key determines its newly constructed root, if any. The dummy
leaf for other heads overapproximates the finite family by at most one root. -/
def rps14Produced : Tree × Tree → Tree
  | (.leaf,b) => .stem b
  | (.stem x,b) => .fork x b
  | _ => .leaf

def rps14ProducedRoots (C : List (Tree × Tree)) : List Tree := C.map rps14Produced

/-- A semantic constructor invariant; no compiler or source cost is assumed. -/
theorem rps14Trace_roots {a b r : Tree} {T : List (Tree × Tree)} (h : rps14Trace a b r T) :
    ∀ B : List Tree, rps14RootCover a B → rps14RootCover b B →
      (∀ q ∈ T, rps14Produced q ∈ B) → rps14RootCover r B := by
  induction h with
  | leaf z =>
    intro B ha hb hp
    exact rps14RootCover_stem (hp (.leaf,z) (by simp)) hb
  | stem x z =>
    intro B ha hb hp
    exact rps14RootCover_fork (hp (.stem x,z) (by simp)) (rps14RootCover_stem_child ha) hb
  | k y z =>
    intro B ha hb hp
    exact rps14RootCover_fork_right ha
  | @s x y z xz yz r A B C h1 h2 h3 ih1 ih2 ih3 =>
    intro D ha hb hp
    have hx := rps14RootCover_stem_child (rps14RootCover_fork_left ha)
    have hy := rps14RootCover_fork_right ha
    have hxz := ih1 D hx hb (fun q hq => hp q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))))
    have hyz := ih2 D hy hb (fun q hq => hp q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))
    exact ih3 D hxz hyz (fun q hq => hp q (List.mem_append_left _ (List.mem_append_right _ hq)))
  | tleaf w x y =>
    intro B ha hb hp
    exact rps14RootCover_fork_left (rps14RootCover_fork_left ha)
  | @tstem w x y u r A h ih =>
    intro B ha hb hp
    exact ih B (rps14RootCover_fork_right (rps14RootCover_fork_left ha))
      (rps14RootCover_stem_child hb) (fun q hq => hp q (List.mem_append_left _ hq))
  | @tfork w x y u v yu r A B h1 h2 ih1 ih2 =>
    intro D ha hb hp
    have hyu := ih1 D (rps14RootCover_fork_right ha) (rps14RootCover_fork_left hb)
      (fun q hq => hp q (List.mem_append_left _ (List.mem_append_left _ hq)))
    exact ih2 D hyu (rps14RootCover_fork_right hb)
      (fun q hq => hp q (List.mem_append_left _ (List.mem_append_right _ hq)))

/-- The complete-key family, rather than trace length, bounds new roots. -/
theorem rps14Trace_root_cover {a b r : Tree} {T C : List (Tree × Tree)}
    (ht : rps14Trace a b r T) (hc : ∀ q ∈ T, q ∈ C) :
    rps14RootCover r (rps14Subterms a ++ rps14Subterms b ++ rps14ProducedRoots C) ∧
      (rps14ProducedRoots C).length=C.length := by
  refine ⟨rps14Trace_roots ht _
    (fun q hq => List.mem_append_left _ (List.mem_append_left _ hq))
    (fun q hq => List.mem_append_left _ (List.mem_append_right _ hq)) ?_,?_⟩
  · intro q hq
    exact List.mem_append_right _ (List.mem_map.2 ⟨q,hc q hq,rfl⟩)
  · simp only [rps14ProducedRoots,List.length_map]

theorem rps14Subterms_length (t : Tree) : (rps14Subterms t).length=t.size := by
  induction t <;> simp_all [rps14Subterms,Tree.size,List.length_append]

/-- Include fixed program roots and the argument-pair root explicitly. All
remaining fresh roots are labeled by complete compiler application pairs. -/
def rps14ModuleRootPoly (A : rps14Module) (f : Nat) : RptPoly :=
  .add (rps14RuntimePoly A) (.c ((rps14ModuleCompile A f).size+1))

/-- **Tier-indexed graph/subterm potential, independent of safe-tree size.**
The result's inherited normal and safe subterms are separated from a finite
family of new roots bounded by an extracted program polynomial. This is a
graph-potential statement; no heap implementation time is inferred. -/
theorem rps14Module_MaxPoly (A : rps14Module) (hA : rps14ModuleCheck A=true)
    (f : Nat) (hf : f<(rps14ModuleProgram A).length) (n s : Tree) :
    ∃ F : List Tree, rps14RootCover ((rps14ModuleValues A n s)[f]?.getD .leaf)
      (rps14Subterms n ++ rps14Subterms s ++ F) ∧
      F.length ≤ (rps14ModuleRootPoly A f).coef*(n.size+1)^(rps14ModuleRootPoly A f).deg := by
  obtain ⟨body,hbody,hseg⟩ := rps14Module_segment A hA (rps14ModuleProgram A) (fun _ _ => rfl)
    n.size f hf n s (Nat.le_refl _)
  obtain ⟨T,C,ht,hc,hw⟩ := rps14Segment_entry hseg
  have ht' : rps14Trace (rps14ModuleCompile A f) (.fork n s)
      ((rps14ModuleValues A n s)[f]?.getD .leaf) T := by
    simpa only [rps14ModuleCompile,fxEntry_eq hbody] using ht
  have hc' : ∀ q ∈ T, q ∈ C := by simpa only [List.nil_append] using hc
  obtain ⟨hr,hroots⟩ := rps14Trace_root_cover ht' hc'
  refine ⟨rps14Subterms (rps14ModuleCompile A f) ++ [.fork n s] ++ rps14ProducedRoots C,?_,?_⟩
  · apply rps14RootCover_mono hr
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hq))
      · rcases List.mem_cons.1 hq with hq | hq
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by simp only [List.mem_singleton]; exact hq)))
        · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_append_right _ hq)
  · have he := RptPoly.ev_le (rps14ModuleRootPoly A f) n.size
    have hleft : (rps14ModuleRootPoly A f).ev n.size=
        rps14ModuleBudget A n.size+18+((rps14ModuleCompile A f).size+1) := by
      simp only [rps14ModuleRootPoly,rps14RuntimePoly,RptPoly.ev,rps14ModulePoly_ev]
    rw [hleft] at he
    simp only [List.length_append,List.length_singleton,rps14Subterms_length,hroots]
    omega

end Tree
end TreeCalculus

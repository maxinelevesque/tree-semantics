/-
# Contextual simulation of the LTC I dispatcher

**`apply_i`** applies an already assembled I value to any constructor
region in exactly three interactions: app/fork, dispatch/leaf, and
onLeaf/leaf. The result is exactly the argument region at the result
attachment. All six consumed agents disappear; external wiring, interface
and scalar loops are preserved through exact local replacements.

The I rule belongs to Zya's LTC V5 [disp], `disp-ic.md` §3.1. The proof is
about the independently designed interaction table and W1's actual firing.

Not proved here. The remaining eight contextual dispatch simulations and
general `StrictEval` soundness are not proved by this single-rule result.
-/
import TreeCalculus.LtcNetSoundBuild
import TreeCalculus.IxRegionSurgery

namespace TreeCalculus.Ltc.Interaction

open Ix

/-- The constructor value whose application is LTC's I contraction [disp]. -/
def iValue : Tree := .fork .leaf .leaf

/-- Contextual I contraction returns the whole argument, with no leftover cell. -/
theorem apply_i (x : Tree) : Ix.Region.ApplyAt application table iValue x x 3 := by
  intro N a fs xs q hw ha hf hx hn hq hout
  cases hf.shape with
  | @fork p b t u cs ds hop hb hleft hright =>
    cases hleft with
    | @leaf p₀ c hbc hc =>
      cases hright with
      | @leaf p₁ d hbd hd =>
        have nd : (a :: b :: c :: d :: xs).Nodup := by simpa using hn
        have nd₁ := List.nodup_cons.mp nd
        have nd₂ := List.nodup_cons.mp nd₁.2
        have nd₃ := List.nodup_cons.mp nd₂.2
        have nd₄ := List.nodup_cons.mp nd₃.2
        have apart (z : Name) (hz : z ∈ c :: d :: xs) : z ≠ a ∧ z ≠ b := by
          constructor
          · intro he; exact nd₁.1 (by simp [← he, hz])
          · intro he; exact nd₂.1 (he ▸ hz)
        have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
          not_or.mpr ⟨hout a (by simp), hout b (by simp)⟩
        have h₁ : Enabled N appFork a b := ⟨ha, hb, hop, .inl (by intro he; cases he)⟩
        have wr₁ := table_wellFormed appFork (by decide)
        let e := Name.made a b 0
        let N₁ := fire N appFork a b
        have wf₁ : WF N₁ := fire_wf hw wr₁ ha hb hop
        have ea : (N.agents a).isSome := by rw [ha]; rfl
        have fresh (z : Name) (hz : z ∈ c :: d :: xs) : z ≠ e := by
          intro he
          have hp : (N.agents z).isSome := by
            rcases List.mem_cons.mp hz with he | hz
            · rw [he, hc]; rfl
            · rcases List.mem_cons.mp hz with he | hz
              · rw [he, hd]; rfl
              · exact hx.shape.present hz
          rw [he, hw.fresh ea 0] at hp
          cases hp
        have c₁ : N₁.agents c = some .leaf :=
          (fire_agents_old hw ea (by rw [hc]; rfl)
            (apart c (by simp)).1 (apart c (by simp)).2).trans hc
        have d₁ : N₁.agents d = some .leaf :=
          (fire_agents_old hw ea (by rw [hd]; rfl)
            (apart d (by simp)).1 (apart d (by simp)).2).trans hd
        have e₁ : N₁.agents e = some .dispatch := fire_agents_created N appFork a b 0
        have oldQ : N.wire (appFork.oldAux a b 1) = some q := by
          simpa [Ix.Rule.oldAux, appFork, signature] using hw.wiring.reverse hq
        have cqAway : ¬ ((Port.principal c).owner = some a ∨
            (Port.principal c).owner = some b) := by
          simpa [Port.owner, not_or] using apart c (by simp)
        have dqAway : ¬ ((Port.principal d).owner = some a ∨
            (Port.principal d).owner = some b) := by
          simpa [Port.owner, not_or] using apart d (by simp)
        have oldC : N.wire (appFork.oldAux a b 2) = some (.principal c) := by
          simpa [Ix.Rule.oldAux, appFork, signature] using hbc
        have oldD : N.wire (appFork.oldAux a b 3) = some (.principal d) := by
          simpa [Ix.Rule.oldAux, appFork, signature] using hbd
        have ec : N₁.wire (.principal e) = some (.principal c) :=
          wf₁.wiring.reverse (Lazy.boundary_to_cell hw wr₁ h₁
            (i := 2) (k := 0) (j := 0) (by decide) oldC (by decide) cqAway)
        have ed : N₁.wire (.auxiliary e 0) = some (.principal d) :=
          wf₁.wiring.reverse (Lazy.boundary_to_cell hw wr₁ h₁
            (i := 3) (k := 0) (j := 1) (by decide) oldD (by decide) dqAway)
        have eq : N₁.wire q = some (.auxiliary e 2) :=
          Lazy.boundary_to_cell hw wr₁ h₁ (i := 1) (k := 0) (j := 3)
            (by decide) oldQ (by decide) qAway
        have oldX : Ix.Region.RegionShape constructors N (appFork.oldAux a b 0) x xs := by
          simpa [Ix.Rule.oldAux, appFork, signature] using hx.shape
        have x₁ : Ix.Region.RegionShape constructors N₁ (.auxiliary e 1) x xs :=
          oldX.reconnect_frame (k := 0) (j := 2) hw wr₁ h₁ (fun z hz => apart z (by simp [hz]))
            (by decide) (by decide)
        have loops₁ : N₁.loops = N.loops := by
          apply Lazy.no_loops_external hw wr₁ h₁ rfl
          intro i hi
          have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
          rcases ei with rfl | rfl | rfl | rfl
          · obtain ⟨z, hz, hm⟩ := oldX.root_exists
            exact ⟨.principal z, hz, by
              simpa [Port.owner, not_or] using apart z (by simp [hm])⟩
          · exact ⟨q, oldQ, qAway⟩
          · exact ⟨.principal c, oldC, cqAway⟩
          · exact ⟨.principal d, oldD, dqAway⟩
        have change₁ : Ix.Region.LocalChange N N₁ (a :: b :: c :: d :: xs) (e :: c :: d :: xs) :=
          (Lazy.fire_local_change hw wr₁ h₁ loops₁).keep (kept := c :: d :: xs) (by
            intro z hz
            rcases List.mem_cons.mp hz with he | hz
            · subst z; rw [c₁]; rfl
            · rcases List.mem_cons.mp hz with he | hz
              · subst z; rw [d₁]; rfl
              · exact x₁.present hz)
        have qAfter : ∀ z ∈ e :: c :: d :: xs, q.owner ≠ some z :=
          change₁.external_owner hw (by rw [hq]; rfl) (by
            intro z hz
            exact hout z (by simpa using hz))
        have dxAway : ∀ z ∈ d :: xs, z ≠ e ∧ z ≠ c := by
          intro z hz
          exact ⟨fresh z (by simp [hz]), by
            intro he
            exact nd₃.1 (he ▸ hz)⟩
        have h₂ : Enabled N₁ dispatchLeaf e c :=
          ⟨e₁, c₁, ec, .inl (by intro he; cases he)⟩
        have wr₂ := table_wellFormed dispatchLeaf (by decide)
        let f := Name.made e c 0
        let N₂ := fire N₁ dispatchLeaf e c
        have wf₂ : WF N₂ := fire_wf wf₁ wr₂ e₁ c₁ ec
        have ep : (N₁.agents e).isSome := by rw [e₁]; rfl
        have d₂ : N₂.agents d = some .leaf :=
          (fire_agents_old wf₁ ep (by rw [d₁]; rfl)
            (dxAway d (by simp)).1 (dxAway d (by simp)).2).trans d₁
        have f₂ : N₂.agents f = some .onLeaf := fire_agents_created N₁ dispatchLeaf e c 0
        have oldD₁ : N₁.wire (dispatchLeaf.oldAux e c 0) = some (.principal d) := by
          simpa [Ix.Rule.oldAux, dispatchLeaf, signature] using ed
        have oldQ₁ : N₁.wire (dispatchLeaf.oldAux e c 2) = some q := by
          simpa [Ix.Rule.oldAux, dispatchLeaf, signature] using wf₁.wiring.reverse eq
        have dAway₁ : ¬ ((Port.principal d).owner = some e ∨
            (Port.principal d).owner = some c) := by
          simpa [Port.owner, not_or] using dxAway d (by simp)
        have qAway₁ : ¬ (q.owner = some e ∨ q.owner = some c) :=
          not_or.mpr ⟨qAfter e (by simp), qAfter c (by simp)⟩
        have fd : N₂.wire (.principal f) = some (.principal d) :=
          wf₂.wiring.reverse (Lazy.boundary_to_cell wf₁ wr₂ h₂
            (i := 0) (k := 0) (j := 0) (by decide) oldD₁ (by decide) dAway₁)
        have fq : N₂.wire q = some (.auxiliary f 1) :=
          Lazy.boundary_to_cell wf₁ wr₂ h₂ (i := 2) (k := 0) (j := 2)
            (by decide) oldQ₁ (by decide) qAway₁
        have oldX₁ : Ix.Region.RegionShape constructors N₁ (dispatchLeaf.oldAux e c 1) x xs := by
          simpa [Ix.Rule.oldAux, dispatchLeaf, signature] using x₁
        have x₂ : Ix.Region.RegionShape constructors N₂ (.auxiliary f 0) x xs :=
          oldX₁.reconnect_frame (k := 0) (j := 1) wf₁ wr₂ h₂ (fun z hz => dxAway z (by simp [hz]))
            (by decide) (by decide)
        have loops₂ : N₂.loops = N₁.loops := by
          apply Lazy.no_loops_external wf₁ wr₂ h₂ rfl
          intro i hi
          have ei : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
          rcases ei with rfl | rfl | rfl
          · exact ⟨.principal d, oldD₁, dAway₁⟩
          · obtain ⟨z, hz, hm⟩ := oldX₁.root_exists
            exact ⟨.principal z, hz, by
              simpa [Port.owner, not_or] using dxAway z (by simp [hm])⟩
          · exact ⟨q, oldQ₁, qAway₁⟩
        have change₂ : Ix.Region.LocalChange N₁ N₂ (e :: c :: d :: xs) (f :: d :: xs) :=
          (Lazy.fire_local_change wf₁ wr₂ h₂ loops₂).keep (kept := d :: xs) (by
            intro z hz
            rcases List.mem_cons.mp hz with he | hz
            · subst z; rw [d₂]; rfl
            · exact x₂.present hz)
        have qAfter₂ : ∀ z ∈ f :: d :: xs, q.owner ≠ some z :=
          change₂.external_owner wf₁ (by rw [eq]; rfl) qAfter
        have xpAway : ∀ z ∈ xs, z ≠ f ∧ z ≠ d := by
          intro z hz
          constructor
          · intro he
            have hp := x₁.present hz
            rw [he, wf₁.fresh ep 0] at hp
            cases hp
          · intro he; exact nd₄.1 (he ▸ hz)
        have h₃ : Enabled N₂ ruleI f d := ⟨f₂, d₂, fd, .inl (by intro he; cases he)⟩
        have wr₃ := table_wellFormed ruleI (by decide)
        let N₃ := fire N₂ ruleI f d
        have oldQ₂ : N₂.wire (ruleI.oldAux f d 1) = some q := by
          simpa [Ix.Rule.oldAux, ruleI, signature] using wf₂.wiring.reverse fq
        have oldX₂ : Ix.Region.RegionShape constructors N₂ (ruleI.oldAux f d 0) x xs := by
          simpa [Ix.Rule.oldAux, ruleI, signature] using x₂
        have qAway₂ : ¬ (q.owner = some f ∨ q.owner = some d) :=
          not_or.mpr ⟨qAfter₂ f (by simp), qAfter₂ d (by simp)⟩
        have x₃ : Ix.Region.RegionShape constructors N₃ q x xs :=
          oldX₂.return_frame wf₂ wr₃ h₃ xpAway (by decide) (by decide) oldQ₂
            (by decide) qAway₂
        have loops₃ : N₃.loops = N₂.loops := by
          apply Lazy.no_loops_external wf₂ wr₃ h₃ rfl
          intro i hi
          have ei : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
          rcases ei with rfl | rfl
          · obtain ⟨z, hz, hm⟩ := oldX₂.root_exists
            exact ⟨.principal z, hz, by simpa [Port.owner, not_or] using xpAway z hm⟩
          · exact ⟨q, oldQ₂, qAway₂⟩
        have change₃ : Ix.Region.LocalChange N₂ N₃ (f :: d :: xs) xs :=
          (Lazy.fire_local_change wf₂ wr₃ h₃ loops₃).keep (kept := xs)
            (fun z hz => x₃.present hz)
        have total := (change₁.trans change₂ hw).trans change₃ hw
        refine ⟨N₃, xs, ?_, ⟨x₃, hx.distinct, ?_⟩, ?_⟩
        · exact .step (h₁.step (by decide)) (.step (h₂.step (by decide))
            (.step (h₃.step (by decide)) (.refl _)))
        · intro z hz
          exact hout z (by simp [hz])
        · exact total

end TreeCalculus.Ltc.Interaction

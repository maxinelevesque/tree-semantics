/-
# Contextual LTC W dispatch

**`dispatch_w`** simulates the W rule [disp],
`disp-ic.md` §3.1, in an arbitrary well-formed containing net.
It preserves the exact external graph and returns the value-substituted
RHS circuit after three dispatch interactions plus the exact
copied constructor volume.

Not proved here. This module does not evaluate the returned applications
or assert completeness of strict evaluation for unrestricted reduction.
-/
import TreeCalculus.LtcNetSoundTemplate

namespace TreeCalculus.Ltc.Interaction

open Ix

/-- Contextual W dispatch with exact support and count [disp]. -/
theorem dispatch_w (x0 x1 : Tree) :
    DispatchAt (.fork (.stem .leaf) x0) x1 (.app (.app (.value x0) (.value x1)) (.value x1)) (3 + Ix.Region.volume x1) := by
  intro N a fs xs q hw ha hf hx hn hq hout
  cases hf.shape with
  | @fork pb b tb ub namesb ns0 wireb hb leftb rightb =>
    cases leftb with
    | @stem pc c tc namesc wirec hc childc =>
      cases childc with
      | @leaf pd d wired hd =>
        have ndSource : [[a], [b], [c], [d], ns0, xs].flatten.Nodup := by
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using hn
        have initialPerm : [[a], [b], [c], [d], ns0, xs].flatten.Perm [[a], [b], [c], [d], ns0, xs].flatten :=
          (List.Perm.refl _).flatten
        have ndWhole : ([a, b, c, d] ++ (ns0 ++ xs)).Nodup := by
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using initialPerm.nodup_iff.mp ndSource
        have nd0 := (List.nodup_append.mp ndWhole).1
        have ndVars : (ns0 ++ xs).Nodup := (List.nodup_append.mp ndWhole).2.1
        have awayVars : ∀ z ∈ (ns0 ++ xs), z ∉ [a, b, c, d] := by
          intro z hz hz'
          exact (List.nodup_append.mp ndWhole).2.2 z hz' z hz rfl
        have presentVars : ∀ z ∈ (ns0 ++ xs), (N.agents z).isSome := by
          intro z hz
          simp only [List.mem_append] at hz
          rcases hz with hz | hz
          · exact rightb.present hz
          · exact hx.shape.present hz
        have outq0 : ∀ z ∈ [a, b, c, d], q.owner ≠ some z := by
          intro z hz
          apply hout z
          have hm : z ∈ [[a], [b], [c], [d], ns0, xs].flatten :=
            initialPerm.mem_iff.mpr (by
              have hm : z ∈ [a, b, c, d] ++ (ns0 ++ xs) := List.mem_append_left _ hz
              simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using hm)
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using hm
        obtain ⟨root0, rootWire0, rootMem0⟩ := rightb.root_exists
        have outv00 : ∀ z ∈ [a, b, c, d], (Port.principal root0).owner ≠ some z := by
          intro z hz he
          have eq : root0 = z := Option.some.inj he
          exact awayVars root0 (by simp only [List.mem_append]; exact (Or.inl rootMem0)) (eq.symm ▸ hz)
        obtain ⟨root1, rootWire1, rootMem1⟩ := hx.shape.root_exists
        have outv10 : ∀ z ∈ [a, b, c, d], (Port.principal root1).owner ≠ some z := by
          intro z hz he
          have eq : root1 = z := Option.some.inj he
          exact awayVars root1 (by simp only [List.mem_append]; exact (Or.inr rootMem1)) (eq.symm ▸ hz)
        let e := Name.made a b 0
        let cut1 : Ix.Region.Cut N appFork a b := {
          wf := hw
          rule := table_wellFormed appFork (by decide)
          enabled := ⟨ha, hb, wireb, .inl (by intro he; cases he)⟩
          ends := fun i => match i with | 0 => (Port.principal root1) | 1 => q | 2 => (Port.principal c) | 3 => (Port.principal root0) | _ => q
          boundary := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl
            · simpa [Ix.Rule.oldAux, appFork, signature] using rootWire1
            · simpa [Ix.Rule.oldAux, appFork, signature] using (hw.wiring.reverse hq)
            · simpa [Ix.Rule.oldAux, appFork, signature] using wirec
            · simpa [Ix.Rule.oldAux, appFork, signature] using rootWire0
          outside := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl
            · exact outside_pair (a := a) (b := b) outv10 (by simp) (by simp)
            · exact outside_pair (a := a) (b := b) outq0 (by simp) (by simp)
            · exact Ix.Region.pair_port_apart nd0 (by simp) rfl
            · exact outside_pair (a := a) (b := b) outv00 (by simp) (by simp)
          zero := rfl }
        let N1 := cut1.result
        have wf1 : WF N1 := cut1.wellFormed
        have kept1 : ∀ z ∈ [c, d], (N.agents z).isSome := by
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · rw [hc]; rfl
          · rw [hd]; rfl
        have change1 : Ix.Region.LocalChange N N1 [a, b, c, d] [e, c, d] :=
          cut1.change [c, d] kept1 (fun z hz => Ix.Region.pair_apart nd0 hz)
        have nd1 : [e, c, d].Nodup :=
          cut1.distinct [c, d] kept1 (List.nodup_cons.mp (List.nodup_cons.mp nd0).2).2
        have cKind1 : N1.agents c = some .stem :=
          cut1.old hc (Ix.Region.pair_apart (c := c) nd0 (by simp)).1 (Ix.Region.pair_apart (c := c) nd0 (by simp)).2
        have dKind1 : N1.agents d = some .leaf :=
          cut1.old hd (Ix.Region.pair_apart (c := d) nd0 (by simp)).1 (Ix.Region.pair_apart (c := d) nd0 (by simp)).2
        have eKind : N1.agents e = some .dispatch := fire_agents_created N appFork a b 0
        have w1_0 : N1.wire (Port.auxiliary c 0) = some (Port.principal d) :=
          cut1.wire wired (Ix.Region.pair_port_apart nd0 (by simp) rfl) (Ix.Region.pair_port_apart nd0 (by simp) rfl)
        have w1_1 : N1.wire (Port.principal e) = some (Port.principal c) :=
          cut1.link (p := (.cell 0 0)) (q := (.boundary 2)) (by decide) (by decide) (by decide)
        have w1_2 : N1.wire (Port.auxiliary e 0) = some (Port.principal root0) :=
          cut1.link (p := (.cell 0 1)) (q := (.boundary 3)) (by decide) (by decide) (by decide)
        have w1_3 : N1.wire (Port.auxiliary e 1) = some (Port.principal root1) :=
          cut1.link (p := (.cell 0 2)) (q := (.boundary 0)) (by decide) (by decide) (by decide)
        have w1_4 : N1.wire (Port.auxiliary e 2) = some q :=
          cut1.link (p := (.cell 0 3)) (q := (.boundary 1)) (by decide) (by decide) (by decide)
        have outq1 : ∀ z ∈ [e, c, d], q.owner ≠ some z :=
          change1.external_owner hw (by rw [hq]; rfl) outq0
        have outv01 : ∀ z ∈ [e, c, d], (Port.principal root0).owner ≠ some z :=
          change1.external_owner hw (by rw [(hw.wiring.reverse rootWire0)]; rfl) outv00
        have outv11 : ∀ z ∈ [e, c, d], (Port.principal root1).owner ≠ some z :=
          change1.external_owner hw (by rw [(hw.wiring.reverse rootWire1)]; rfl) outv10
        let g := Name.made e c 0
        let cut2 : Ix.Region.Cut N1 dispatchStem e c := {
          wf := wf1
          rule := table_wellFormed dispatchStem (by decide)
          enabled := ⟨eKind, cKind1, w1_1, .inl (by intro he; cases he)⟩
          ends := fun i => match i with | 0 => (Port.principal root0) | 1 => (Port.principal root1) | 2 => q | 3 => (Port.principal d) | _ => q
          boundary := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl
            · simpa [Ix.Rule.oldAux, dispatchStem, signature] using w1_2
            · simpa [Ix.Rule.oldAux, dispatchStem, signature] using w1_3
            · simpa [Ix.Rule.oldAux, dispatchStem, signature] using w1_4
            · simpa [Ix.Rule.oldAux, dispatchStem, signature] using w1_0
          outside := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl
            · exact outside_pair (a := e) (b := c) outv01 (by simp) (by simp)
            · exact outside_pair (a := e) (b := c) outv11 (by simp) (by simp)
            · exact outside_pair (a := e) (b := c) outq1 (by simp) (by simp)
            · exact Ix.Region.pair_port_apart nd1 (by simp) rfl
          zero := rfl }
        let N2 := cut2.result
        have wf2 : WF N2 := cut2.wellFormed
        have kept2 : ∀ z ∈ [d], (N1.agents z).isSome := by
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl
          rw [dKind1]; rfl
        have change2 : Ix.Region.LocalChange N1 N2 [e, c, d] [g, d] :=
          cut2.change [d] kept2 (fun z hz => Ix.Region.pair_apart nd1 hz)
        have nd2 : [g, d].Nodup :=
          cut2.distinct [d] kept2 (List.nodup_cons.mp (List.nodup_cons.mp nd1).2).2
        have dKind2 : N2.agents d = some .leaf :=
          cut2.old dKind1 (Ix.Region.pair_apart (c := d) nd1 (by simp)).1 (Ix.Region.pair_apart (c := d) nd1 (by simp)).2
        have gKind : N2.agents g = some .onStem := fire_agents_created N1 dispatchStem e c 0
        have w2_0 : N2.wire (Port.principal g) = some (Port.principal d) :=
          cut2.link (p := (.cell 0 0)) (q := (.boundary 3)) (by decide) (by decide) (by decide)
        have w2_1 : N2.wire (Port.auxiliary g 0) = some (Port.principal root0) :=
          cut2.link (p := (.cell 0 1)) (q := (.boundary 0)) (by decide) (by decide) (by decide)
        have w2_2 : N2.wire (Port.auxiliary g 1) = some (Port.principal root1) :=
          cut2.link (p := (.cell 0 2)) (q := (.boundary 1)) (by decide) (by decide) (by decide)
        have w2_3 : N2.wire (Port.auxiliary g 2) = some q :=
          cut2.link (p := (.cell 0 3)) (q := (.boundary 2)) (by decide) (by decide) (by decide)
        have outq2 : ∀ z ∈ [g, d], q.owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_4)]; rfl) outq1
        have outv02 : ∀ z ∈ [g, d], (Port.principal root0).owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_2)]; rfl) outv01
        have outv12 : ∀ z ∈ [g, d], (Port.principal root1).owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_3)]; rfl) outv11
        let z0 := Name.made g d 0
        let z1 := Name.made g d 1
        let z2 := Name.made g d 2
        let cut3 : Ix.Region.Cut N2 ruleW g d := {
          wf := wf2
          rule := table_wellFormed ruleW (by decide)
          enabled := ⟨gKind, dKind2, w2_0, .inl (by intro he; cases he)⟩
          ends := fun i => match i with | 0 => (Port.principal root0) | 1 => (Port.principal root1) | 2 => q | _ => q
          boundary := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
            rcases casesI with rfl | rfl | rfl
            · simpa [Ix.Rule.oldAux, ruleW, signature] using w2_1
            · simpa [Ix.Rule.oldAux, ruleW, signature] using w2_2
            · simpa [Ix.Rule.oldAux, ruleW, signature] using w2_3
          outside := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
            rcases casesI with rfl | rfl | rfl
            · exact outside_pair (a := g) (b := d) outv02 (by simp) (by simp)
            · exact outside_pair (a := g) (b := d) outv12 (by simp) (by simp)
            · exact outside_pair (a := g) (b := d) outq2 (by simp) (by simp)
          zero := rfl }
        let N3 := cut3.result
        have wf3 : WF N3 := cut3.wellFormed
        have change3 : Ix.Region.LocalChange N2 N3 [g, d] [z0, z1, z2] :=
          cut3.change [] (by intro z hz; cases hz) (by intro z hz; cases hz)
        have nd3 : [z0, z1, z2].Nodup :=
          cut3.distinct [] (by intro z hz; cases hz) (by simp)
        have z0Kind : N3.agents z0 = some .dup := fire_agents_created N2 ruleW g d 0
        have z1Kind : N3.agents z1 = some .app := fire_agents_created N2 ruleW g d 1
        have z2Kind : N3.agents z2 = some .app := fire_agents_created N2 ruleW g d 2
        have w3_0 : N3.wire (Port.principal z0) = some (Port.principal root1) :=
          cut3.link (p := (.cell 0 0)) (q := (.boundary 1)) (by decide) (by decide) (by decide)
        have w3_1 : N3.wire (Port.auxiliary z0 0) = some (Port.auxiliary z1 0) :=
          cut3.link (p := (.cell 0 1)) (q := (.cell 1 1)) (by decide) (by decide) (by decide)
        have w3_2 : N3.wire (Port.auxiliary z0 1) = some (Port.auxiliary z2 0) :=
          cut3.link (p := (.cell 0 2)) (q := (.cell 2 1)) (by decide) (by decide) (by decide)
        have w3_3 : N3.wire (Port.principal z1) = some (Port.principal root0) :=
          cut3.link (p := (.cell 1 0)) (q := (.boundary 0)) (by decide) (by decide) (by decide)
        have w3_4 : N3.wire (Port.auxiliary z1 1) = some (Port.principal z2) :=
          cut3.link (p := (.cell 1 2)) (q := (.cell 2 0)) (by decide) (by decide) (by decide)
        have w3_5 : N3.wire (Port.auxiliary z2 1) = some q :=
          cut3.link (p := (.cell 2 2)) (q := (.boundary 2)) (by decide) (by decide) (by decide)
        have total := (change1.trans change2 hw).trans change3 hw
        have steps : Steps table N 3 N3 :=
          .step (cut1.enabled.step (by decide)) (.step (cut2.enabled.step (by decide))
            (.step (cut3.enabled.step (by decide)) (.refl _)))
        have region0 : Ix.Region.RegionShape constructors N3 (Port.principal z1) x0 ns0 :=
          rightb.retarget_known total
            (fun z hz => awayVars z (List.mem_append_left _ hz)) rootWire0 w3_3
        have region1 : Ix.Region.RegionShape constructors N3 (Port.principal z0) x1 xs :=
          hx.shape.retarget_known total
            (fun z hz => awayVars z (List.mem_append_right _ hz)) rootWire1 w3_0
        have baseDistinct : ((ns0 ++ xs) ++ [z0, z1, z2]).Nodup :=
          Ix.Region.LocalChange.nodup_kept total nd3 ndVars presentVars awayVars
        have presentAfter : ∀ z ∈ ns0 ++ xs, (N3.agents z).isSome := by
          intro z hz
          rw [total.agents z (awayVars z hz) (total.disjoint_after (presentVars z hz) (awayVars z hz))]
          exact presentVars z hz
        have beforeChange : Ix.Region.LocalChange N N3 (a :: ((b :: ((c :: [d]) ++ ns0)) ++ xs)) (z0 :: z1 :: z2 :: (ns0 ++ xs)) := by
          apply (total.keep (kept := ns0 ++ xs) presentAfter).congr <;> intro z <;>
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_assoc, or_left_comm, or_comm, false_or]
        have qOutside : ∀ z ∈ (z0 :: z1 :: z2 :: (ns0 ++ xs)), q.owner ≠ some z :=
          beforeChange.external_owner hw (by rw [hq]; rfl) hout
        have partsPerm : [ns0, xs, [z0], [z1], [z2]].flatten.Perm [[z0], xs, [z1], [z2], ns0].flatten :=
          (((((((List.Perm.swap [z0] xs [[z1], [z2]]).cons ns0).trans (List.Perm.swap [z0] ns0 [xs, [z1], [z2]])).trans ((List.Perm.swap xs ns0 [[z1], [z2]]).cons [z0])).trans (((List.Perm.swap [z1] ns0 [[z2]]).cons xs).cons [z0])).trans ((((List.Perm.swap [z2] ns0 []).cons [z1]).cons xs).cons [z0]))).flatten
        have ndParts : ((z0 :: xs) ++ ([z1, z2] ++ ns0)).Nodup := by
          have hp : [ns0, xs, [z0], [z1], [z2]].flatten.Nodup := by
            simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using baseDistinct
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using partsPerm.nodup_iff.mp hp
        have ndResource := (List.nodup_append.mp ndParts).1
        have keptAway : ∀ z ∈ ([z1, z2] ++ ns0), z ∉ z0 :: xs := by
          intro z hz hm
          exact (List.nodup_append.mp ndParts).2.2 z hm z hz rfl
        have inputRegion : ValueRegion N3 (Port.principal z0) x1 xs :=
          ⟨region1, (List.nodup_cons.mp ndResource).2, by
            intro z hz he
            exact (List.nodup_cons.mp ndResource).1 ((Option.some.inj he).symm ▸ hz)⟩
        have keptPorts (z : Name) (hz : z ∈ [z1, z2] ++ ns0) (j : Nat) :
          ∀ c ∈ z0 :: xs, (Port.auxiliary z j).owner ≠ some c := by
          intro c hc he
          exact keptAway z hz ((Option.some.inj he).symm ▸ hc)
        obtain ⟨G, us0, us1, copied, first, second, ndCopies, copyChange⟩ :=
          copy_value x1 N3 z0 xs (Port.auxiliary z1 0) (Port.auxiliary z2 0) wf3 z0Kind
            inputRegion ndResource (by simp [z1, z2]) (wf3.wiring.reverse w3_1)
            (wf3.wiring.reverse w3_2)
            (fun z hz => ⟨keptPorts z1 (by simp) 0 z hz, keptPorts z2 (by simp) 0 z hz⟩)
        have bReturned := region0.frame_change copyChange
          (fun z hz => keptAway z (by simp [hz])) (by
            intro z hz he
            exact keptAway z1 (by simp) ((Option.some.inj he).symm ▸ hz))
        have a1 : G.agents z1 = some .app := copyChange.preserve_agent z1Kind (keptAway z1 (by simp))
        have a2 : G.agents z2 = some .app := copyChange.preserve_agent z2Kind (keptAway z2 (by simp))
        have outputWire : G.wire q = some (Port.auxiliary z2 1) :=
          copyChange.wires _ _ (wf3.wiring.reverse w3_5) (by
            intro z hz
            exact qOutside z (by simp only [List.mem_cons, List.mem_append] at hz ⊢; rcases hz with rfl | hz; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr (Or.inr hz)))))
            (keptPorts z2 (by simp) 1)
        have insideWire : G.wire (Port.principal z2) = some (Port.auxiliary z1 1) :=
          copyChange.wires _ _ (wf3.wiring.reverse w3_4) (by
            intro z hz he
            exact keptAway z2 (by simp) ((Option.some.inj he).symm ▸ hz))
            (keptPorts z1 (by simp) 1)
        have presentKept : ∀ z ∈ [z1, z2] ++ ns0, (N3.agents z).isSome := by
          intro z hz
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (rfl | rfl) | hz
          · rw [z1Kind]; rfl
          · rw [z2Kind]; rfl
          · exact region0.present hz
        have ndKept := (List.nodup_append.mp ndParts).2.1
        have ndNew := Ix.Region.LocalChange.nodup_kept copyChange ndCopies ndKept presentKept keptAway
        have outputDistinct : (z2 :: ((z1 :: (ns0 ++ us0)) ++ us1)).Nodup := by
          have hp : [[z1], [z2], ns0, us0, us1].flatten.Nodup := by
            simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using ndNew
          have perm : [[z1], [z2], ns0, us0, us1].flatten.Perm
              [[z2], [z1], ns0, us0, us1].flatten := (List.Perm.swap _ _ _).flatten
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using perm.nodup_iff.mp hp
        have keptPresentAfter : ∀ z ∈ [z1, z2] ++ ns0, (G.agents z).isSome := by
          intro z hz
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (rfl | rfl) | hz
          · rw [a1]; rfl
          · rw [a2]; rfl
          · exact bReturned.present hz
        have copiedKept : Ix.Region.LocalChange N3 G (z0 :: z1 :: z2 :: (ns0 ++ xs)) (z2 :: ((z1 :: (ns0 ++ us0)) ++ us1)) := by
          apply (copyChange.keep (kept := [z1, z2] ++ ns0) keptPresentAfter).congr <;>
            intro z <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_assoc, or_left_comm, or_comm, false_or]
        have finalChange := beforeChange.trans copiedKept hw
        exact ⟨G, (z2 :: ((z1 :: (ns0 ++ us0)) ++ us1)), steps.trans copied,
          ⟨.app outputWire a2 (.app insideWire a1 (.value bReturned) (.value first.shape))
            (.value second.shape), outputDistinct,
            finalChange.external_owner hw (by rw [hq]; rfl) hout⟩, finalChange⟩

end TreeCalculus.Ltc.Interaction

/-
# Contextual LTC Tf dispatch

**`dispatch_tf`** simulates the Tf rule [disp],
`disp-ic.md` §3.1, in an arbitrary well-formed containing net.
It preserves the exact external graph and returns the value-substituted
RHS circuit after three dispatch interactions.

Not proved here. This module does not evaluate the returned applications
or assert completeness of strict evaluation for unrestricted reduction.
-/
import TreeCalculus.LtcNetSoundTemplate

namespace TreeCalculus.Ltc.Interaction

open Ix

/-- Contextual Tf dispatch with exact support and count [disp]. -/
theorem dispatch_tf (x0 x1 x2 x3 x4 : Tree) :
    DispatchAt (.fork (.fork x0 x1) x2) (.fork x3 x4) (.app (.app (.app (.app (.value x2) (.value x0)) (.value x1)) (.value x3)) (.value x4)) 3 := by
  intro N a fs xs q hw ha hf hx hn hq hout
  cases hf.shape with
  | @fork pb b tb ub namesb ns2 wireb hb leftb rightb =>
    cases leftb with
    | @fork pc c tc uc ns0 ns1 wirec hc leftc rightc =>
      cases hx.shape with
      | @fork pd d td ud ns3 ns4 wired hd leftd rightd =>
        have ndSource : [[a], [b], [c], ns0, ns1, ns2, [d], ns3, ns4].flatten.Nodup := by
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using hn
        have initialPerm : [[a], [b], [c], ns0, ns1, ns2, [d], ns3, ns4].flatten.Perm [[a], [b], [c], [d], ns0, ns1, ns2, ns3, ns4].flatten :=
          (((((((((List.Perm.swap [d] ns2 [ns3, ns4]).cons ns1).cons ns0).cons [c]).cons [b]).cons [a]).trans (((((List.Perm.swap [d] ns1 [ns2, ns3, ns4]).cons ns0).cons [c]).cons [b]).cons [a])).trans ((((List.Perm.swap [d] ns0 [ns1, ns2, ns3, ns4]).cons [c]).cons [b]).cons [a]))).flatten
        have ndWhole : ([a, b, c, d] ++ (ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4))))).Nodup := by
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using initialPerm.nodup_iff.mp ndSource
        have nd0 := (List.nodup_append.mp ndWhole).1
        have ndVars : (ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4)))).Nodup := (List.nodup_append.mp ndWhole).2.1
        have awayVars : ∀ z ∈ (ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4)))), z ∉ [a, b, c, d] := by
          intro z hz hz'
          exact (List.nodup_append.mp ndWhole).2.2 z hz' z hz rfl
        have presentVars : ∀ z ∈ (ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4)))), (N.agents z).isSome := by
          intro z hz
          simp only [List.mem_append] at hz
          rcases hz with hz | hz | hz | hz | hz
          · exact leftc.present hz
          · exact rightc.present hz
          · exact rightb.present hz
          · exact leftd.present hz
          · exact rightd.present hz
        have outq0 : ∀ z ∈ [a, b, c, d], q.owner ≠ some z := by
          intro z hz
          apply hout z
          have hm : z ∈ [[a], [b], [c], ns0, ns1, ns2, [d], ns3, ns4].flatten :=
            initialPerm.mem_iff.mpr (by
              have hm : z ∈ [a, b, c, d] ++ (ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4)))) := List.mem_append_left _ hz
              simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using hm)
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using hm
        obtain ⟨root0, rootWire0, rootMem0⟩ := leftc.root_exists
        have outv00 : ∀ z ∈ [a, b, c, d], (Port.principal root0).owner ≠ some z := by
          intro z hz he
          have eq : root0 = z := Option.some.inj he
          exact awayVars root0 (by simp only [List.mem_append]; exact (Or.inl rootMem0)) (eq.symm ▸ hz)
        obtain ⟨root1, rootWire1, rootMem1⟩ := rightc.root_exists
        have outv10 : ∀ z ∈ [a, b, c, d], (Port.principal root1).owner ≠ some z := by
          intro z hz he
          have eq : root1 = z := Option.some.inj he
          exact awayVars root1 (by simp only [List.mem_append]; exact (Or.inr (Or.inl rootMem1))) (eq.symm ▸ hz)
        obtain ⟨root2, rootWire2, rootMem2⟩ := rightb.root_exists
        have outv20 : ∀ z ∈ [a, b, c, d], (Port.principal root2).owner ≠ some z := by
          intro z hz he
          have eq : root2 = z := Option.some.inj he
          exact awayVars root2 (by simp only [List.mem_append]; exact (Or.inr (Or.inr (Or.inl rootMem2)))) (eq.symm ▸ hz)
        obtain ⟨root3, rootWire3, rootMem3⟩ := leftd.root_exists
        have outv30 : ∀ z ∈ [a, b, c, d], (Port.principal root3).owner ≠ some z := by
          intro z hz he
          have eq : root3 = z := Option.some.inj he
          exact awayVars root3 (by simp only [List.mem_append]; exact (Or.inr (Or.inr (Or.inr (Or.inl rootMem3))))) (eq.symm ▸ hz)
        obtain ⟨root4, rootWire4, rootMem4⟩ := rightd.root_exists
        have outv40 : ∀ z ∈ [a, b, c, d], (Port.principal root4).owner ≠ some z := by
          intro z hz he
          have eq : root4 = z := Option.some.inj he
          exact awayVars root4 (by simp only [List.mem_append]; exact (Or.inr (Or.inr (Or.inr (Or.inr rootMem4))))) (eq.symm ▸ hz)
        let e := Name.made a b 0
        let cut1 : Ix.Region.Cut N appFork a b := {
          wf := hw
          rule := table_wellFormed appFork (by decide)
          enabled := ⟨ha, hb, wireb, .inl (by intro he; cases he)⟩
          ends := fun i => match i with | 0 => (Port.principal d) | 1 => q | 2 => (Port.principal c) | 3 => (Port.principal root2) | _ => q
          boundary := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl
            · simpa [Ix.Rule.oldAux, appFork, signature] using wired
            · simpa [Ix.Rule.oldAux, appFork, signature] using (hw.wiring.reverse hq)
            · simpa [Ix.Rule.oldAux, appFork, signature] using wirec
            · simpa [Ix.Rule.oldAux, appFork, signature] using rootWire2
          outside := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl
            · exact Ix.Region.pair_port_apart nd0 (by simp) rfl
            · exact outside_pair (a := a) (b := b) outq0 (by simp) (by simp)
            · exact Ix.Region.pair_port_apart nd0 (by simp) rfl
            · exact outside_pair (a := a) (b := b) outv20 (by simp) (by simp)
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
        have cKind1 : N1.agents c = some .fork :=
          cut1.old hc (Ix.Region.pair_apart (c := c) nd0 (by simp)).1 (Ix.Region.pair_apart (c := c) nd0 (by simp)).2
        have dKind1 : N1.agents d = some .fork :=
          cut1.old hd (Ix.Region.pair_apart (c := d) nd0 (by simp)).1 (Ix.Region.pair_apart (c := d) nd0 (by simp)).2
        have eKind : N1.agents e = some .dispatch := fire_agents_created N appFork a b 0
        have w1_0 : N1.wire (Port.auxiliary c 0) = some (Port.principal root0) :=
          cut1.wire rootWire0 (Ix.Region.pair_port_apart nd0 (by simp) rfl) (outside_pair (a := a) (b := b) outv00 (by simp) (by simp))
        have w1_1 : N1.wire (Port.auxiliary c 1) = some (Port.principal root1) :=
          cut1.wire rootWire1 (Ix.Region.pair_port_apart nd0 (by simp) rfl) (outside_pair (a := a) (b := b) outv10 (by simp) (by simp))
        have w1_2 : N1.wire (Port.auxiliary d 0) = some (Port.principal root3) :=
          cut1.wire rootWire3 (Ix.Region.pair_port_apart nd0 (by simp) rfl) (outside_pair (a := a) (b := b) outv30 (by simp) (by simp))
        have w1_3 : N1.wire (Port.auxiliary d 1) = some (Port.principal root4) :=
          cut1.wire rootWire4 (Ix.Region.pair_port_apart nd0 (by simp) rfl) (outside_pair (a := a) (b := b) outv40 (by simp) (by simp))
        have w1_4 : N1.wire (Port.principal e) = some (Port.principal c) :=
          cut1.link (p := (.cell 0 0)) (q := (.boundary 2)) (by decide) (by decide) (by decide)
        have w1_5 : N1.wire (Port.auxiliary e 0) = some (Port.principal root2) :=
          cut1.link (p := (.cell 0 1)) (q := (.boundary 3)) (by decide) (by decide) (by decide)
        have w1_6 : N1.wire (Port.auxiliary e 1) = some (Port.principal d) :=
          cut1.link (p := (.cell 0 2)) (q := (.boundary 0)) (by decide) (by decide) (by decide)
        have w1_7 : N1.wire (Port.auxiliary e 2) = some q :=
          cut1.link (p := (.cell 0 3)) (q := (.boundary 1)) (by decide) (by decide) (by decide)
        have outq1 : ∀ z ∈ [e, c, d], q.owner ≠ some z :=
          change1.external_owner hw (by rw [hq]; rfl) outq0
        have outv01 : ∀ z ∈ [e, c, d], (Port.principal root0).owner ≠ some z :=
          change1.external_owner hw (by rw [(hw.wiring.reverse rootWire0)]; rfl) outv00
        have outv11 : ∀ z ∈ [e, c, d], (Port.principal root1).owner ≠ some z :=
          change1.external_owner hw (by rw [(hw.wiring.reverse rootWire1)]; rfl) outv10
        have outv21 : ∀ z ∈ [e, c, d], (Port.principal root2).owner ≠ some z :=
          change1.external_owner hw (by rw [(hw.wiring.reverse rootWire2)]; rfl) outv20
        have outv31 : ∀ z ∈ [e, c, d], (Port.principal root3).owner ≠ some z :=
          change1.external_owner hw (by rw [(hw.wiring.reverse rootWire3)]; rfl) outv30
        have outv41 : ∀ z ∈ [e, c, d], (Port.principal root4).owner ≠ some z :=
          change1.external_owner hw (by rw [(hw.wiring.reverse rootWire4)]; rfl) outv40
        let g := Name.made e c 0
        let cut2 : Ix.Region.Cut N1 dispatchFork e c := {
          wf := wf1
          rule := table_wellFormed dispatchFork (by decide)
          enabled := ⟨eKind, cKind1, w1_4, .inl (by intro he; cases he)⟩
          ends := fun i => match i with | 0 => (Port.principal root2) | 1 => (Port.principal d) | 2 => q | 3 => (Port.principal root0) | 4 => (Port.principal root1) | _ => q
          boundary := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl | rfl
            · simpa [Ix.Rule.oldAux, dispatchFork, signature] using w1_5
            · simpa [Ix.Rule.oldAux, dispatchFork, signature] using w1_6
            · simpa [Ix.Rule.oldAux, dispatchFork, signature] using w1_7
            · simpa [Ix.Rule.oldAux, dispatchFork, signature] using w1_0
            · simpa [Ix.Rule.oldAux, dispatchFork, signature] using w1_1
          outside := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl | rfl
            · exact outside_pair (a := e) (b := c) outv21 (by simp) (by simp)
            · exact Ix.Region.pair_port_apart nd1 (by simp) rfl
            · exact outside_pair (a := e) (b := c) outq1 (by simp) (by simp)
            · exact outside_pair (a := e) (b := c) outv01 (by simp) (by simp)
            · exact outside_pair (a := e) (b := c) outv11 (by simp) (by simp)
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
        have dKind2 : N2.agents d = some .fork :=
          cut2.old dKind1 (Ix.Region.pair_apart (c := d) nd1 (by simp)).1 (Ix.Region.pair_apart (c := d) nd1 (by simp)).2
        have gKind : N2.agents g = some .onFork := fire_agents_created N1 dispatchFork e c 0
        have w2_0 : N2.wire (Port.auxiliary d 0) = some (Port.principal root3) :=
          cut2.wire w1_2 (Ix.Region.pair_port_apart nd1 (by simp) rfl) (outside_pair (a := e) (b := c) outv31 (by simp) (by simp))
        have w2_1 : N2.wire (Port.auxiliary d 1) = some (Port.principal root4) :=
          cut2.wire w1_3 (Ix.Region.pair_port_apart nd1 (by simp) rfl) (outside_pair (a := e) (b := c) outv41 (by simp) (by simp))
        have w2_2 : N2.wire (Port.principal g) = some (Port.principal d) :=
          cut2.link (p := (.cell 0 0)) (q := (.boundary 1)) (by decide) (by decide) (by decide)
        have w2_3 : N2.wire (Port.auxiliary g 0) = some (Port.principal root0) :=
          cut2.link (p := (.cell 0 1)) (q := (.boundary 3)) (by decide) (by decide) (by decide)
        have w2_4 : N2.wire (Port.auxiliary g 1) = some (Port.principal root1) :=
          cut2.link (p := (.cell 0 2)) (q := (.boundary 4)) (by decide) (by decide) (by decide)
        have w2_5 : N2.wire (Port.auxiliary g 2) = some (Port.principal root2) :=
          cut2.link (p := (.cell 0 3)) (q := (.boundary 0)) (by decide) (by decide) (by decide)
        have w2_6 : N2.wire (Port.auxiliary g 3) = some q :=
          cut2.link (p := (.cell 0 4)) (q := (.boundary 2)) (by decide) (by decide) (by decide)
        have outq2 : ∀ z ∈ [g, d], q.owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_7)]; rfl) outq1
        have outv02 : ∀ z ∈ [g, d], (Port.principal root0).owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_0)]; rfl) outv01
        have outv12 : ∀ z ∈ [g, d], (Port.principal root1).owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_1)]; rfl) outv11
        have outv22 : ∀ z ∈ [g, d], (Port.principal root2).owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_5)]; rfl) outv21
        have outv32 : ∀ z ∈ [g, d], (Port.principal root3).owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_2)]; rfl) outv31
        have outv42 : ∀ z ∈ [g, d], (Port.principal root4).owner ≠ some z :=
          change2.external_owner wf1 (by rw [(wf1.wiring.reverse w1_3)]; rfl) outv41
        let z0 := Name.made g d 0
        let z1 := Name.made g d 1
        let z2 := Name.made g d 2
        let z3 := Name.made g d 3
        let cut3 : Ix.Region.Cut N2 ruleTf g d := {
          wf := wf2
          rule := table_wellFormed ruleTf (by decide)
          enabled := ⟨gKind, dKind2, w2_2, .inl (by intro he; cases he)⟩
          ends := fun i => match i with | 0 => (Port.principal root0) | 1 => (Port.principal root1) | 2 => (Port.principal root2) | 3 => q | 4 => (Port.principal root3) | 5 => (Port.principal root4) | _ => q
          boundary := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by change i < 6 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl
            · simpa [Ix.Rule.oldAux, ruleTf, signature] using w2_3
            · simpa [Ix.Rule.oldAux, ruleTf, signature] using w2_4
            · simpa [Ix.Rule.oldAux, ruleTf, signature] using w2_5
            · simpa [Ix.Rule.oldAux, ruleTf, signature] using w2_6
            · simpa [Ix.Rule.oldAux, ruleTf, signature] using w2_0
            · simpa [Ix.Rule.oldAux, ruleTf, signature] using w2_1
          outside := by
            intro i hi
            have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by change i < 6 at hi; omega
            rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl
            · exact outside_pair (a := g) (b := d) outv02 (by simp) (by simp)
            · exact outside_pair (a := g) (b := d) outv12 (by simp) (by simp)
            · exact outside_pair (a := g) (b := d) outv22 (by simp) (by simp)
            · exact outside_pair (a := g) (b := d) outq2 (by simp) (by simp)
            · exact outside_pair (a := g) (b := d) outv32 (by simp) (by simp)
            · exact outside_pair (a := g) (b := d) outv42 (by simp) (by simp)
          zero := rfl }
        let N3 := cut3.result
        have wf3 : WF N3 := cut3.wellFormed
        have change3 : Ix.Region.LocalChange N2 N3 [g, d] [z0, z1, z2, z3] :=
          cut3.change [] (by intro z hz; cases hz) (by intro z hz; cases hz)
        have nd3 : [z0, z1, z2, z3].Nodup :=
          cut3.distinct [] (by intro z hz; cases hz) (by simp)
        have z0Kind : N3.agents z0 = some .app := fire_agents_created N2 ruleTf g d 0
        have z1Kind : N3.agents z1 = some .app := fire_agents_created N2 ruleTf g d 1
        have z2Kind : N3.agents z2 = some .app := fire_agents_created N2 ruleTf g d 2
        have z3Kind : N3.agents z3 = some .app := fire_agents_created N2 ruleTf g d 3
        have w3_0 : N3.wire (Port.principal z0) = some (Port.principal root2) :=
          cut3.link (p := (.cell 0 0)) (q := (.boundary 2)) (by decide) (by decide) (by decide)
        have w3_1 : N3.wire (Port.auxiliary z0 0) = some (Port.principal root0) :=
          cut3.link (p := (.cell 0 1)) (q := (.boundary 0)) (by decide) (by decide) (by decide)
        have w3_2 : N3.wire (Port.auxiliary z0 1) = some (Port.principal z1) :=
          cut3.link (p := (.cell 0 2)) (q := (.cell 1 0)) (by decide) (by decide) (by decide)
        have w3_3 : N3.wire (Port.auxiliary z1 0) = some (Port.principal root1) :=
          cut3.link (p := (.cell 1 1)) (q := (.boundary 1)) (by decide) (by decide) (by decide)
        have w3_4 : N3.wire (Port.auxiliary z1 1) = some (Port.principal z2) :=
          cut3.link (p := (.cell 1 2)) (q := (.cell 2 0)) (by decide) (by decide) (by decide)
        have w3_5 : N3.wire (Port.auxiliary z2 0) = some (Port.principal root3) :=
          cut3.link (p := (.cell 2 1)) (q := (.boundary 4)) (by decide) (by decide) (by decide)
        have w3_6 : N3.wire (Port.auxiliary z2 1) = some (Port.principal z3) :=
          cut3.link (p := (.cell 2 2)) (q := (.cell 3 0)) (by decide) (by decide) (by decide)
        have w3_7 : N3.wire (Port.auxiliary z3 0) = some (Port.principal root4) :=
          cut3.link (p := (.cell 3 1)) (q := (.boundary 5)) (by decide) (by decide) (by decide)
        have w3_8 : N3.wire (Port.auxiliary z3 1) = some q :=
          cut3.link (p := (.cell 3 2)) (q := (.boundary 3)) (by decide) (by decide) (by decide)
        have total := (change1.trans change2 hw).trans change3 hw
        have steps : Steps table N 3 N3 :=
          .step (cut1.enabled.step (by decide)) (.step (cut2.enabled.step (by decide))
            (.step (cut3.enabled.step (by decide)) (.refl _)))
        have region2 : Ix.Region.RegionShape constructors N3 (Port.principal z0) x2 ns2 :=
          rightb.retarget_known total (fun z hz => awayVars z (by simp only [List.mem_append]; exact (Or.inr (Or.inr (Or.inl hz))))) rootWire2 w3_0
        have region0 : Ix.Region.RegionShape constructors N3 (Port.auxiliary z0 0) x0 ns0 :=
          leftc.retarget_known total (fun z hz => awayVars z (by simp only [List.mem_append]; exact (Or.inl hz))) rootWire0 w3_1
        have region1 : Ix.Region.RegionShape constructors N3 (Port.auxiliary z1 0) x1 ns1 :=
          rightc.retarget_known total (fun z hz => awayVars z (by simp only [List.mem_append]; exact (Or.inr (Or.inl hz)))) rootWire1 w3_3
        have region3 : Ix.Region.RegionShape constructors N3 (Port.auxiliary z2 0) x3 ns3 :=
          leftd.retarget_known total (fun z hz => awayVars z (by simp only [List.mem_append]; exact (Or.inr (Or.inr (Or.inr (Or.inl hz)))))) rootWire3 w3_5
        have region4 : Ix.Region.RegionShape constructors N3 (Port.auxiliary z3 0) x4 ns4 :=
          rightd.retarget_known total (fun z hz => awayVars z (by simp only [List.mem_append]; exact (Or.inr (Or.inr (Or.inr (Or.inr hz)))))) rootWire4 w3_7
        have shaped : Ix.Region.CircuitShape constructors application N3 q (.app (.app (.app (.app (.value x2) (.value x0)) (.value x1)) (.value x3)) (.value x4)) (z3 :: ((z2 :: ((z1 :: ((z0 :: (ns2 ++ ns0)) ++ ns1)) ++ ns3)) ++ ns4)) :=
          (.app (wf3.wiring.reverse w3_8) z3Kind (.app (wf3.wiring.reverse w3_6) z2Kind (.app (wf3.wiring.reverse w3_4) z1Kind (.app (wf3.wiring.reverse w3_2) z0Kind (.value region2) (.value region0)) (.value region1)) (.value region3)) (.value region4))
        have baseDistinct : ((ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4)))) ++ [z0, z1, z2, z3]).Nodup :=
          Ix.Region.LocalChange.nodup_kept total nd3 ndVars presentVars awayVars
        have finishPerm : [ns0, ns1, ns2, ns3, ns4, [z0], [z1], [z2], [z3]].flatten.Perm [[z3], [z2], [z1], [z0], ns2, ns0, ns1, ns3, ns4].flatten :=
          ((((((((((((((((((((((((((((((((((((List.Perm.swap [z3] [z2] []).cons [z1]).cons [z0]).cons ns4).cons ns3).cons ns2).cons ns1).cons ns0).trans (((((((List.Perm.swap [z3] [z1] [[z2]]).cons [z0]).cons ns4).cons ns3).cons ns2).cons ns1).cons ns0)).trans ((((((List.Perm.swap [z3] [z0] [[z1], [z2]]).cons ns4).cons ns3).cons ns2).cons ns1).cons ns0)).trans (((((List.Perm.swap [z3] ns4 [[z0], [z1], [z2]]).cons ns3).cons ns2).cons ns1).cons ns0)).trans ((((List.Perm.swap [z3] ns3 [ns4, [z0], [z1], [z2]]).cons ns2).cons ns1).cons ns0)).trans (((List.Perm.swap [z3] ns2 [ns3, ns4, [z0], [z1], [z2]]).cons ns1).cons ns0)).trans ((List.Perm.swap [z3] ns1 [ns2, ns3, ns4, [z0], [z1], [z2]]).cons ns0)).trans (List.Perm.swap [z3] ns0 [ns1, ns2, ns3, ns4, [z0], [z1], [z2]])).trans ((((((((List.Perm.swap [z2] [z1] []).cons [z0]).cons ns4).cons ns3).cons ns2).cons ns1).cons ns0).cons [z3])).trans (((((((List.Perm.swap [z2] [z0] [[z1]]).cons ns4).cons ns3).cons ns2).cons ns1).cons ns0).cons [z3])).trans ((((((List.Perm.swap [z2] ns4 [[z0], [z1]]).cons ns3).cons ns2).cons ns1).cons ns0).cons [z3])).trans (((((List.Perm.swap [z2] ns3 [ns4, [z0], [z1]]).cons ns2).cons ns1).cons ns0).cons [z3])).trans ((((List.Perm.swap [z2] ns2 [ns3, ns4, [z0], [z1]]).cons ns1).cons ns0).cons [z3])).trans (((List.Perm.swap [z2] ns1 [ns2, ns3, ns4, [z0], [z1]]).cons ns0).cons [z3])).trans ((List.Perm.swap [z2] ns0 [ns1, ns2, ns3, ns4, [z0], [z1]]).cons [z3])).trans ((((((((List.Perm.swap [z1] [z0] []).cons ns4).cons ns3).cons ns2).cons ns1).cons ns0).cons [z2]).cons [z3])).trans (((((((List.Perm.swap [z1] ns4 [[z0]]).cons ns3).cons ns2).cons ns1).cons ns0).cons [z2]).cons [z3])).trans ((((((List.Perm.swap [z1] ns3 [ns4, [z0]]).cons ns2).cons ns1).cons ns0).cons [z2]).cons [z3])).trans (((((List.Perm.swap [z1] ns2 [ns3, ns4, [z0]]).cons ns1).cons ns0).cons [z2]).cons [z3])).trans ((((List.Perm.swap [z1] ns1 [ns2, ns3, ns4, [z0]]).cons ns0).cons [z2]).cons [z3])).trans (((List.Perm.swap [z1] ns0 [ns1, ns2, ns3, ns4, [z0]]).cons [z2]).cons [z3])).trans ((((((((List.Perm.swap [z0] ns4 []).cons ns3).cons ns2).cons ns1).cons ns0).cons [z1]).cons [z2]).cons [z3])).trans (((((((List.Perm.swap [z0] ns3 [ns4]).cons ns2).cons ns1).cons ns0).cons [z1]).cons [z2]).cons [z3])).trans ((((((List.Perm.swap [z0] ns2 [ns3, ns4]).cons ns1).cons ns0).cons [z1]).cons [z2]).cons [z3])).trans (((((List.Perm.swap [z0] ns1 [ns2, ns3, ns4]).cons ns0).cons [z1]).cons [z2]).cons [z3])).trans ((((List.Perm.swap [z0] ns0 [ns1, ns2, ns3, ns4]).cons [z1]).cons [z2]).cons [z3])).trans ((((((List.Perm.swap ns2 ns1 [ns3, ns4]).cons ns0).cons [z0]).cons [z1]).cons [z2]).cons [z3])).trans (((((List.Perm.swap ns2 ns0 [ns1, ns3, ns4]).cons [z0]).cons [z1]).cons [z2]).cons [z3]))).flatten
        have finishDistinct : (z3 :: ((z2 :: ((z1 :: ((z0 :: (ns2 ++ ns0)) ++ ns1)) ++ ns3)) ++ ns4)).Nodup := by
          have hp : [ns0, ns1, ns2, ns3, ns4, [z0], [z1], [z2], [z3]].flatten.Nodup := by
            simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using baseDistinct
          simpa only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] using finishPerm.nodup_iff.mp hp
        have presentAfter : ∀ z ∈ (ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4)))), (N3.agents z).isSome := by
          intro z hz
          rw [total.agents z (awayVars z hz) (total.disjoint_after (presentVars z hz) (awayVars z hz))]
          exact presentVars z hz
        have finalChange : Ix.Region.LocalChange N N3 (a :: ((b :: ((c :: (ns0 ++ ns1)) ++ ns2)) ++ (d :: (ns3 ++ ns4)))) (z3 :: ((z2 :: ((z1 :: ((z0 :: (ns2 ++ ns0)) ++ ns1)) ++ ns3)) ++ ns4)) := by
          apply (total.keep (kept := (ns0 ++ (ns1 ++ (ns2 ++ (ns3 ++ ns4))))) presentAfter).congr <;> intro z <;>
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_assoc, or_left_comm, or_comm, false_or]
        exact ⟨N3, (z3 :: ((z2 :: ((z1 :: ((z0 :: (ns2 ++ ns0)) ++ ns1)) ++ ns3)) ++ ns4)), steps, ⟨shaped, finishDistinct,
          finalChange.external_owner hw (by rw [hq]; rfl) hout⟩, finalChange⟩

end TreeCalculus.Ltc.Interaction

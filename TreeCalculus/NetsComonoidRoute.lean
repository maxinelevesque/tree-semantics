/-
# An early counit shortcut on a pending duplicator port

**`pending_route_runs`** works in any well-formed valid net whose upstream
copier holds a tree `t`, whose downstream copier still holds a port of that
upstream copier, and whose eraser consumes a downstream output. Ordinary
copy/copy/erase takes `3 * size t` interactions to a common residual net;
shortcutting the downstream copier before its input is a tree takes only
`size t` interactions to exactly that residual net.

**`pending_route_unique`** extends this to any finishing surrounding context
and every interleaving schedule: normal forms coincide and the early shortcut
saves exactly `2 * size t`. `short_wf` and `short_fresh` justify the early
shortcut's well-formedness and the upstream copy's freshness, rather than
assuming them as extra hypotheses. The observational consequence is literal
normal-form equality, hence equality of every designated tree read-back;
counts agree after the explicitly stated saving.

Not proved here. A shortcut moved backwards across an arbitrary producing
prefix is not covered: the upstream principal input here must already be a
tree. Nor is a general rewrite relation containing shortcuts proved confluent.
The cost saving is not equality of unadjusted interaction counts.
-/
import TreeCalculus.NetsComonoidPending

namespace TreeCalculus.INet.Comonoid

private theorem subst_pending (n m : Name) (hnm : n ≠ m) (u : W) (t : Tree) (w : W) :
    (w.subst n (fun _ => u)).subst m (fun _ => W.ofTree t) =
      (w.subst m (fun _ => W.ofTree t)).subst n
        (fun _ => u.subst m (fun _ => W.ofTree t)) := by
  induction w with
  | leaf => rfl
  | stem w ih => simp only [W.subst, ih]
  | fork w v ih₁ ih₂ => simp only [W.subst, ih₁, ih₂]
  | port x i =>
    by_cases hxn : x = n
    · subst x; simp [W.subst, hnm]
    · by_cases hxm : x = m
      · subst x; simp [W.subst, Ne.symm hnm, W.subst_ofTree]
      · simp [W.subst, hxn, hxm]

/-- Applying a supply commutes with a shortcut after substituting its input. -/
theorem supply_short (N : Net) (n e m : Name) (hnm : n ≠ m) (u : W) (t : Tree) :
    supply (short N n e u) m (W.ofTree t) =
      short (supply N m (W.ofTree t)) n e (u.subst m (fun _ => W.ofTree t)) := by
  apply Net.ext'
  · intro x
    by_cases hxn : x = n
    · subst x; simp [INet.supply, short, unera, hnm]
    · by_cases hxm : x = m
      · subst x; simp [INet.supply, short, unera, Ne.symm hnm]
      · simp only [INet.supply, short, unera, hxn, hxm, ite_false, Option.map_map]
        congr 1
        funext w
        exact subst_pending n m hnm u t w
  · intro x
    by_cases hxe : x = e
    · simp [INet.supply, short, unera, hxe]
    · simp only [INet.supply, short, unera, hxe, ite_false, Option.map_map]
      congr 1
      funext w
      exact subst_pending n m hnm u t w
  · simp only [INet.supply, short, unera, List.map_map]
    congr 1
    funext w
    exact subst_pending n m hnm u t w

/-- Removing agents and substituting wires preserves the name antichains. -/
theorem short_wf {N : Net} (hN : WF N) (n e : Name) (u : W) : WF (short N n e u) := by
  have hd : ∀ x, ((short N n e u).dup x).isSome → (N.dup x).isSome := by
    intro x hx
    by_cases he : x = n
    · simp [short, unera, INet.supply, he] at hx
    · simpa [short, unera, INet.supply, he] using hx
  have he : ∀ x, ((short N n e u).era x).isSome → (N.era x).isSome := by
    intro x hx
    by_cases he : x = e
    · simp [short, unera, INet.supply, he] at hx
    · simpa [short, unera, INet.supply, he] using hx
  exact ⟨fun x r hx hy => hN.1 x r (hd x hx) (hd (x ++ r) hy),
    fun x r hx hy => hN.2 x r (he x hx) (he (x ++ r) hy)⟩

/-- A shortcut with no references below `m` preserves freshness for `m`. -/
theorem short_fresh {N : Net} {m : Name} (hN : Fresh N m) (n e : Name) (u : W)
    (hu : u.Free (Below m)) : Fresh (short N n e u) m := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [short, unera, INet.supply, h₁ x hx]
  · intro x w hx
    by_cases he : x = n
    · simp [short, unera, INet.supply, he] at hx
    · apply SFree.map h₂ (fun _ => hu) x w
      simpa [short, unera, INet.supply, he] using hx
  · intro x w hx
    by_cases he : x = e
    · simp [short, unera, he] at hx
    · apply SFree.map h₃ (fun _ => hu) x w
      simpa [short, unera, INet.supply, he] using hx
  · intro w hw
    simp only [short, unera, INet.supply, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact W.free_subst (fun _ => hu) (h₄ v hv)

/-- An early shortcut on a pending port joins ordinary copying/erasure with exact costs. -/
theorem pending_route_runs {N : Net} {m n e : Name} {i j : Bool} (t : Tree)
    (hN : WF N) (hV : Valid N) (hnm : n ≠ m)
    (hm : N.dup m = some (W.ofTree t)) (hn : N.dup n = some (W.port m i))
    (he : N.era e = some (W.port n j)) :
    Steps N (3 * Tree.size t) (short (supply N m (W.ofTree t)) n e (W.ofTree t)) ∧
    Steps (short N n e (W.port m i)) (Tree.size t)
      (short (supply N m (W.ofTree t)) n e (W.ofTree t)) := by
  have hfm : Fresh N m := hV.fresh hN (by simp [hm])
  have h₁ := copy_run t N m hm hfm
  have hn' : (supply N m (W.ofTree t)).dup n = some (W.ofTree t) := by
    simp [INet.supply, hnm, hn, W.subst]
  have he' : (supply N m (W.ofTree t)).era e = some (W.port n j) := by
    simp [INet.supply, he, W.subst, hnm]
  have h₂ := short_run t hn' he'
    ((h₁.valid hV).fresh (h₁.wf hN) (by simp [hn']))
    ((h₁.wf hN).2.below_none (by simp [he']))
  have hm' : (short N n e (W.port m i)).dup m = some (W.ofTree t) := by
    simp [short, unera, INet.supply, Ne.symm hnm, hm, W.subst_ofTree]
  have hf' := short_fresh hfm n e (W.port m i) (fun h => h.ne_self rfl)
  have h₃ := copy_run t _ m hm' hf'
  rw [supply_short _ _ _ _ hnm] at h₃
  simp only [W.subst, ite_true] at h₃
  refine ⟨?_, h₃⟩
  have hc : Tree.size t + 2 * Tree.size t = 3 * Tree.size t := by omega
  simpa only [hc] using h₁.trans h₂

/-- In a finishing context every schedule agrees, with the precise early-shortcut saving. -/
theorem pending_route_unique {N F G H : Net} {m n e : Name} {i j : Bool}
    {c k l : Nat} (t : Tree) (hN : WF N) (hV : Valid N) (hnm : n ≠ m)
    (hm : N.dup m = some (W.ofTree t)) (hn : N.dup n = some (W.port m i))
    (he : N.era e = some (W.port n j))
    (hf : Steps (short (supply N m (W.ofTree t)) n e (W.ofTree t)) c F)
    (hF : Normal F) (hg : Steps N k G) (hG : Normal G)
    (hh : Steps (short N n e (W.port m i)) l H) (hH : Normal H) :
    k = l + 2 * Tree.size t ∧ G = H := by
  obtain ⟨h₁, h₂⟩ := pending_route_runs t hN hV hnm hm hn he
  obtain ⟨hk, hgf⟩ := (h₁.trans hf).unique hN hF hg hG
  obtain ⟨hl, hhf⟩ := (h₂.trans hf).unique (short_wf hN _ _ _) hF hh hH
  exact ⟨by omega, hgf.trans hhf.symm⟩

end TreeCalculus.INet.Comonoid

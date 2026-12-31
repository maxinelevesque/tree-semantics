/-
# Exact compilation soundness for normal LTC source terms

**`normal_sound`** proves that raw compilation of any recursively normal
LTC value finishes with precisely its constructor region, correct term
readback, one output port, and no leftover agent or scalar loop. Its exact
length is literal-node size minus one. **`normal_every_run`** bounds every
prefix, extends it to the same named output, identifies all finishing
lengths, and excludes infinite runs. `compile_circuit` gives the generic
circuit representation for every raw compiled term.

The source normal forms belong to Zya's LTC V5 [disp],
`docs/interaction-nets/disp-ic.md` §3.1. The compiler and proofs are independent.

Not proved here. This is the constructor-building fragment: it includes no
source root contraction. General `StrictEval` soundness, including the
K/W-free fragment with its seven dispatch rules, still requires contextual
dispatch simulation. The generic circuit interface does not supply that proof.
-/
import TreeCalculus.LtcNetSoundCompile
import TreeCalculus.LtcNetSoundBuild
import TreeCalculus.IxTreeTerms

namespace TreeCalculus.Ltc.Interaction

/-- LTC raw syntax, using F2's value/application syntax as a circuit index. -/
def rawSyntax : Tm → Ix.TC.Tm
  | .L => .value .leaf
  | .A f x => .app (rawSyntax f) (rawSyntax x)

theorem rawSyntax_code (t : Tm) : (rawSyntax t).code = rawCode t := by
  induction t with
  | L => rfl
  | A f x ihf ihx => simp only [rawSyntax, Ix.TC.Tm.code, rawCode, ihf, ihx]

private theorem map_region {N : Ix.Net Ix.TC.treeSig} {q : Ix.Port}
    {t : Tree} {ns : List Ix.Name} (h : Ix.TC.RegionShape N q t ns) :
    Ix.Region.RegionShape constructors (codeMap.net N) q t ns := by
  induction h with
  | leaf hw hk => exact .leaf hw (congrArg (Option.map codeMap.kind) hk)
  | stem hw hk ht ih => exact .stem hw (congrArg (Option.map codeMap.kind) hk) ih
  | fork hw hk ht hu iht ihu => exact .fork hw (congrArg (Option.map codeMap.kind) hk) iht ihu

private theorem map_circuit {N : Ix.Net Ix.TC.treeSig} {q : Ix.Port}
    {t : Ix.TC.Tm} {ns : List Ix.Name} (h : Ix.TC.CircuitShape N q t ns) :
    Ix.Region.CircuitShape constructors application (codeMap.net N) q t ns := by
  induction h with
  | value h => exact .value (map_region h)
  | app hw hk hf hx ihf ihx =>
    exact .app hw (congrArg (Option.map codeMap.kind) hk) ihf ihx

/-- The existing raw compiler yields a linear generic circuit at free zero. -/
theorem compile_circuit (t : Tm) :
    Ix.Region.Circuit constructors application (compile t) (.free 0)
      (rawSyntax t) (compileNames t) := by
  have hc := Ix.TC.compileTm_circuit (rawSyntax t)
  have hs := map_circuit hc.shape
  have he : codeMap.net (Ix.TC.compileTm (rawSyntax t)) = compile t := by
    rw [compile_eq_code]
    unfold Ix.TC.compileTm
    rw [rawSyntax_code]
  rw [he] at hs
  have hn : Ix.TC.termNames (rawSyntax t) 0 = compileNames t := by
    unfold Ix.TC.termNames compileNames
    rw [rawSyntax_code]
  rw [hn] at hs
  exact ⟨hs, (compile_support t).1, by intro c hc; simp [Ix.Port.owner]⟩

/-- Every normal structural value has a plan using only the two building rules. -/
theorem normal_plan (v : Tree) :
    Ix.Region.Plan application table (rawSyntax (valueTerm v)) v (Ix.Region.volume v - 1) := by
  induction v with
  | leaf => exact .value .leaf
  | stem t ih =>
    have hp : 0 < Ix.Region.volume t := by rw [← valueTerm_size]; exact size_pos _
    have h := Ix.Region.Plan.app (.value .leaf) ih (apply_leaf t)
    have he : 0 + (Ix.Region.volume t - 1) + 1 = Ix.Region.volume (.stem t) - 1 := by
      simp only [Ix.Region.volume, Ix.TC.treeSize] at hp ⊢
      omega
    rw [he] at h
    exact h
  | fork t u iht ihu =>
    have hp : 0 < Ix.Region.volume t := by rw [← valueTerm_size]; exact size_pos _
    have hq : 0 < Ix.Region.volume u := by rw [← valueTerm_size]; exact size_pos _
    have hs := Ix.Region.Plan.app (.value .leaf) iht (apply_leaf t)
    have h := Ix.Region.Plan.app hs ihu (apply_stem t u)
    have he : (0 + (Ix.Region.volume t - 1) + 1) + (Ix.Region.volume u - 1) + 1 =
        Ix.Region.volume (.fork t u) - 1 := by
      simp only [Ix.Region.volume, Ix.TC.treeSize] at hp hq ⊢
      omega
    rw [he] at h
    exact h

/-- Raw compilation of a normal LTC value finishes with that value and no garbage. -/
theorem normal_sound (v : Tree) :
    ∃ G, Ix.Steps table (compile (valueTerm v)) (Ix.Region.volume v - 1) G ∧
      Output G v ∧ Ix.Normal table G ∧
      readback G (Ix.Region.depth v + 1) (.free 0) = some (valueTerm v) := by
  obtain ⟨G, ns, hs, hv, hc⟩ := Ix.Region.eval_circuit_local table_wellFormed
    (normal_plan v) (compile (valueTerm v)) (.free 0) (compileNames (valueTerm v))
    (compile_wf _) (compile_circuit _)
  have ho := Ix.Region.output_of_replacement (compile_support _).2 hv hc rfl rfl
  exact ⟨G, hs, ho, output_normal ho, output_readback ho _ (by omega)⟩

/-- Every schedule on a compiled normal LTC term reaches the same exact result. -/
theorem normal_every_run (v : Tree) :
    ∃ G, Ix.Steps table (compile (valueTerm v)) (Ix.Region.volume v - 1) G ∧ Output G v ∧
      (∀ k M, Ix.Steps table (compile (valueTerm v)) k M →
        k ≤ Ix.Region.volume v - 1 ∧ Ix.Steps table M (Ix.Region.volume v - 1 - k) G) ∧
      (∀ k H, Ix.Steps table (compile (valueTerm v)) k H → Ix.Normal table H →
        k = Ix.Region.volume v - 1 ∧ H = G) ∧
      ¬ ∃ s : Nat → Ix.Net signature, s 0 = compile (valueTerm v) ∧
        ∀ i, Ix.Step table (s i) (s (i + 1)) := by
  obtain ⟨G, hs, ho, hn, _⟩ := normal_sound v
  exact ⟨G, hs, ho, (fun _ _ h => finishing_bound (compile_wf _) hs hn h),
    (fun _ _ h hh => finishing_unique (compile_wf _) hs hn h hh),
    Ix.no_infinite_run table_wellFormed table_deterministic (compile_wf _) hs hn⟩

/-- Every recursively normal LTC term is the interpretation of a constructor tree. -/
theorem Nf.value_tree {t : Tm} (h : Nf t) : ∃ v, valueTerm v = t := by
  induction h with
  | leaf => exact ⟨.leaf, rfl⟩
  | stem ha ih =>
    obtain ⟨v, rfl⟩ := ih
    exact ⟨.stem v, rfl⟩
  | fork ha hb iha ihb =>
    obtain ⟨v, rfl⟩ := iha
    obtain ⟨w, rfl⟩ := ihb
    exact ⟨.fork v w, rfl⟩

/-- Strict evaluation from a normal source compiles soundly, with exact length [disp]. -/
theorem strict_normal_sound {t v : Tm} (he : StrictEval t v) (ht : Nf t) :
    ∃ w G, valueTerm w = v ∧ Ix.Steps table (compile t) (size t - 1) G ∧
      Output G w ∧ readback G (Ix.Region.depth w + 1) (.free 0) = some v := by
  have hv : v = t := (normal_iff_nf t).mpr ht |>.red_eq he.red
  subst v
  obtain ⟨w, rfl⟩ := Nf.value_tree ht
  obtain ⟨G, hs, ho, _, hr⟩ := normal_sound w
  exact ⟨w, G, rfl, by simpa only [valueTerm_size] using hs, ho, hr⟩

end TreeCalculus.Ltc.Interaction

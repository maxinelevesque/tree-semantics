/-
# Reading a compiled circuit from its preorder port labels

**`code_kinds_injective`** proves that the preorder kind word of F2's
constructor/application circuit determines that circuit. The proof uses
`parseCode`, a structural parser with a depth bound. **`portWord_injective`**
recovers a kind word from its complete ordered principal/auxiliary labels.
These readback results concern structural labels, not agent names.

Not proved here. This module alone does not connect labels to an actual
history net or supply a backwards interaction. RevTC is deferred.
-/
import TreeCalculus.IxRevHist

namespace TreeCalculus.Ix.Rev.Hist

def codeDepth : TC.Code → Nat
  | .leaf => 0
  | .stem u => codeDepth u + 1
  | .fork u v | .app u v => max (codeDepth u) (codeDepth v) + 1

/-- Parse exactly one circuit, leaving an arbitrary suffix untouched. -/
def parseCode : Nat → List TC.Kind → Option (TC.Code × List TC.Kind)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, k :: ks => match k with
    | .L => some (.leaf, ks)
    | .S => do
      let (u, rest) ← parseCode fuel ks
      pure (.stem u, rest)
    | .F => do
      let (u, rest) ← parseCode fuel ks
      let (v, rest') ← parseCode fuel rest
      pure (.fork u v, rest')
    | .A => do
      let (u, rest) ← parseCode fuel ks
      let (v, rest') ← parseCode fuel rest
      pure (.app u v, rest')
    | _ => none

theorem parseCode_kinds (c : TC.Code) (tail : List TC.Kind) (fuel : Nat)
    (hf : codeDepth c < fuel) : parseCode fuel (c.kinds ++ tail) = some (c, tail) := by
  induction c generalizing fuel tail with
  | leaf =>
    cases fuel with
    | zero => simp [codeDepth] at hf
    | succ fuel => rfl
  | stem u ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hu : codeDepth u < fuel := by simp only [codeDepth] at hf; omega
      simp [TC.Code.kinds, parseCode, ih tail fuel hu]
  | fork u v ihu ihv =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hu : codeDepth u < fuel := by simp only [codeDepth] at hf; omega
      have hv : codeDepth v < fuel := by simp only [codeDepth] at hf; omega
      simp [TC.Code.kinds, List.append_assoc, parseCode,
        ihu (v.kinds ++ tail) fuel hu, ihv tail fuel hv]
  | app u v ihu ihv =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hu : codeDepth u < fuel := by simp only [codeDepth] at hf; omega
      have hv : codeDepth v < fuel := by simp only [codeDepth] at hf; omega
      simp [TC.Code.kinds, List.append_assoc, parseCode,
        ihu (v.kinds ++ tail) fuel hu, ihv tail fuel hv]

/-- The preorder word distinguishes circuit shapes, including F versus A. -/
theorem code_kinds_injective {c d : TC.Code} (h : c.kinds = d.kinds) : c = d := by
  let fuel := max (codeDepth c) (codeDepth d) + 1
  have hc := parseCode_kinds c [] fuel (by dsimp [fuel]; omega)
  have hd := parseCode_kinds d [] fuel (by dsimp [fuel]; omega)
  rw [h] at hc
  exact congrArg Prod.fst (Option.some.inj (hc.symm.trans hd))

/-- Each cell contributes its principal label followed by its auxiliary labels. -/
def portWord : List TC.Kind → List (TC.Kind × Nat)
  | [] => []
  | k :: ks => (List.range (TC.treeSig.arity k + 1)).map (fun i => (k, i)) ++ portWord ks

theorem portWord_length (ks : List TC.Kind) : (portWord ks).length = archiveCount ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [portWord, archiveCount, ih]

/-- Select the principal entries of the ordered port word. -/
def principalWord (ps : List (TC.Kind × Nat)) : List TC.Kind :=
  ps.filterMap (fun p => if p.2 = 0 then some p.1 else none)

theorem principalWord_portWord (ks : List TC.Kind) : principalWord (portWord ks) = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change ((_ ++ portWord ks).filterMap _) = k :: ks
    rw [List.filterMap_append]
    change principalWord ((List.range (TC.treeSig.arity k + 1)).map (fun i => (k, i))) ++
      principalWord (portWord ks) = k :: ks
    rw [ih]
    have he : principalWord ((List.range (TC.treeSig.arity k + 1)).map (fun i => (k, i))) = [k] := by
      cases k <;> rfl
    rw [he]
    rfl

theorem portWord_injective {ks ls : List TC.Kind} (h : portWord ks = portWord ls) : ks = ls := by
  have he := congrArg principalWord h
  simpa only [principalWord_portWord] using he

end TreeCalculus.Ix.Rev.Hist

/-
# Well-formed compilation of every closed LTC term

**`compile_eq_code`** identifies the existing raw LTC compiler with an
arity-preserving relabeling of F2's finite constructor/application code.
The proof compares stores and wire functions: the compilers list application
output edges in opposite directions, which preserves undirected wiring.
**`compile_wf`** consequently proves all W1 invariants for every closed
compiled LTC term, and `compile_support` gives its exact distinct support.

The source syntax is Zya's LTC V5 [disp], `disp-ic.md` §3.1. This comparison
concerns the independent compilers and does not identify their dispatch rules.

Not proved here. Well-formed compilation alone gives no termination,
simulation, adequacy, or strict evaluation soundness theorem.
-/
import TreeCalculus.LtcNetSoundRegion
import TreeCalculus.IxLedger

namespace TreeCalculus.Ltc.Interaction

/-- Map F2's eight arities into the existing LTC signature. -/
def codeMap : Ix.Polar.Morphism Ix.TC.treeSig signature where
  kind := fun
    | .L => .leaf | .S => .stem | .F => .fork | .A => .app
    | .T => .dispatch | .Sel => .onFork | .D => .dup | .E => .erase
  arity := by intro k; cases k <;> rfl

/-- Raw LTC syntax as F2 code, retaining an application cell at each application. -/
def rawCode : Tm → Ix.TC.Code
  | .L => .leaf
  | .A f x => .app (rawCode f) (rawCode x)

private def baseCells : List Ix.TC.Kind → Nat → List (Ix.Name × Kind)
  | [], _ => []
  | k :: ks, i => (.base i, codeMap.kind k) :: baseCells ks (i + 1)

private theorem baseCells_append (ks ls : List Ix.TC.Kind) (i : Nat) :
    baseCells (ks ++ ls) i = baseCells ks i ++ baseCells ls (i + ks.length) := by
  induction ks generalizing i with
  | nil => simp [baseCells]
  | cons k ks ih =>
    simp [baseCells, ih, Nat.add_left_comm, Nat.add_comm]

private theorem lookup_baseCells (ks : List Ix.TC.Kind) (i : Nat) (n : Ix.Name) :
    lookup (baseCells ks i) n = (Ix.TC.baseStore ks i n).map codeMap.kind := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    by_cases hn : n = .base i <;> simp [baseCells, lookup, Ix.TC.baseStore, hn, ih] <;> rfl

/-- The raw builder allocates a consecutive interval, advancing past every cell. -/
theorem buildPattern_end (t : Tm) (q : Ix.Port) (i : Nat) :
    (buildPattern (termPattern t) q i).2.2 = i + (rawCode t).kinds.length := by
  induction t generalizing q i with
  | L => simp [termPattern, buildPattern, rawCode, Ix.TC.Code.kinds]
  | A f x ihf ihx =>
    simp [termPattern, buildPattern, rawCode, Ix.TC.Code.kinds, ihf, ihx,
      Nat.add_assoc, Nat.add_comm]

private theorem buildPattern_cells_eq (t : Tm) (q : Ix.Port) (i : Nat) :
    (buildPattern (termPattern t) q i).1 = baseCells (rawCode t).kinds i := by
  induction t generalizing q i with
  | L => rfl
  | A f x ihf ihx =>
    simp only [termPattern, buildPattern, rawCode, Ix.TC.Code.kinds, baseCells]
    rw [ihf, ihx, baseCells_append, buildPattern_end]
    rfl

private theorem wireOf_append (xs ys : List (Ix.Port × Ix.Port)) (p : Ix.Port) :
    Ix.wireOf (xs ++ ys) p =
      match Ix.wireOf xs p with
      | some q => some q
      | none => Ix.wireOf ys p := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨a, b⟩
    by_cases ha : p = a <;> by_cases hb : p = b <;> simp_all [Ix.wireOf] <;> rfl

private theorem wireOf_append_congr {xs xs' ys ys' : List (Ix.Port × Ix.Port)}
    (hx : Ix.wireOf xs = Ix.wireOf xs') (hy : Ix.wireOf ys = Ix.wireOf ys') :
    Ix.wireOf (xs ++ ys) = Ix.wireOf (xs' ++ ys') := by
  funext p
  rw [wireOf_append, wireOf_append, hx, hy]

private theorem wireOf_cons_congr {xs ys : List (Ix.Port × Ix.Port)}
    (h : Ix.wireOf xs = Ix.wireOf ys) (a b : Ix.Port) :
    Ix.wireOf ((a, b) :: xs) = Ix.wireOf ((a, b) :: ys) := by
  funext p
  simp only [Ix.wireOf]
  rw [h]

private theorem wireOf_swap (a b : Ix.Port) (xs : List (Ix.Port × Ix.Port)) :
    Ix.wireOf ((a, b) :: xs) = Ix.wireOf ((b, a) :: xs) := by
  funext p
  by_cases ha : p = a <;> by_cases hb : p = b <;> simp_all [Ix.wireOf]

/-- Opposite edge orientations in the two raw compilers have equal wire stores. -/
theorem buildPattern_wires (t : Tm) (q : Ix.Port) (i : Nat) :
    Ix.wireOf (buildPattern (termPattern t) q i).2.1 =
      Ix.wireOf ((rawCode t).links i q) := by
  induction t generalizing q i with
  | L => rfl
  | A f x ihf ihx =>
    simp only [termPattern, buildPattern, rawCode, Ix.TC.Code.links]
    rw [buildPattern_end]
    exact (wireOf_swap _ _ _).trans
      (wireOf_cons_congr (wireOf_append_congr (ihf _ _) (ihx _ _)) _ _)

/-- The existing LTC compiler is the relabeled, well-formed finite raw code. -/
theorem compile_eq_code (t : Tm) : compile t = codeMap.net (rawCode t).net := by
  apply Ix.Net.ext'
  · intro n
    change lookup (buildPattern (termPattern t) (.free 0) 0).1 n =
      (Ix.TC.baseStore (rawCode t).kinds 0 n).map codeMap.kind
    rw [buildPattern_cells_eq]
    exact lookup_baseCells _ _ _
  · intro p
    exact congrFun (buildPattern_wires t (.free 0) 0) p
  · rfl
  · rfl

/-- Every closed compiled LTC term satisfies the complete W1 net invariant. -/
theorem compile_wf (t : Tm) : Ix.WF (compile t) := by
  rw [compile_eq_code]
  exact codeMap.wf (Ix.TC.Code.net_wf _)

/-- Exact, distinct base-name support of raw compilation. -/
def compileNames (t : Tm) : List Ix.Name :=
  (List.range' 0 (rawCode t).kinds.length).map Ix.Name.base

/-- Compilation has exactly its consecutive base names, without duplicates. -/
theorem compile_support (t : Tm) : Ix.Ledger.Support (compile t) (compileNames t) := by
  constructor
  · exact List.Pairwise.map Ix.Name.base (fun _ _ hn he => hn (Ix.Name.base.inj he))
      List.nodup_range'
  · intro n
    rw [compile_eq_code]
    change ((Ix.TC.baseStore (rawCode t).kinds 0 n).map codeMap.kind).isSome ↔ _
    have hm : ((Ix.TC.baseStore (rawCode t).kinds 0 n).map codeMap.kind).isSome = true ↔
        (Ix.TC.baseStore (rawCode t).kinds 0 n).isSome = true := by
      cases Ix.TC.baseStore (rawCode t).kinds 0 n <;> rfl
    exact hm.trans (Ix.TC.baseStore_support (rawCode t).kinds 0 n)

private theorem baseCells_names (ks : List Ix.TC.Kind) (i : Nat) :
    (baseCells ks i).map Prod.fst = (List.range' i ks.length).map Ix.Name.base := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    simp only [baseCells, List.map_cons, List.length_cons, List.range'_succ, ih]

/-- The literal finite compiler store also lists every agent exactly once. -/
theorem compile_cells_nodup (t : Tm) :
    ((compilePattern (termPattern t) 0).cells.map Prod.fst).Nodup := by
  change ((buildPattern (termPattern t) (.free 0) 0).1.map Prod.fst).Nodup
  rw [buildPattern_cells_eq, baseCells_names]
  exact List.Pairwise.map Ix.Name.base (fun _ _ hn he => hn (Ix.Name.base.inj he))
    List.nodup_range'

end TreeCalculus.Ltc.Interaction

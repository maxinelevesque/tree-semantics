/-
# Costed primitives for compiled adaptive controllers

**`gac14Sim_hit`** and **`gac14Sim_timeout`** reuse the actual bounded
interpreter with its strict charge lower bound and explicit upper bound.
**`gac14Sub_run`** executes unary subtraction with exact weight;
**`gac14Decode_run`** converts the interpreter's remaining fuel into the
actual result/cost observation. All primitives are first-order programs
compiled by the existing `fxCompile`/`fxEntry` compiler.

Not proved here. The decoder contract is for the canonical outputs of the
bounded interpreter. Arbitrary malformed observations are not given a
source meaning. Whole-controller compilation is separate.
-/
import TreeCalculus.GatAdaptiveCompileSource

namespace TreeCalculus
namespace Gat

/-- Literal data construction; no executable tree constant is applied. -/
def gac14Lit : Tree → Tree.FO
  | .leaf => .leaf
  | .stem t => .stem (gac14Lit t)
  | .fork a b => .fork (gac14Lit a) (gac14Lit b)

def gac14LitW : Tree → Nat
  | .leaf => 1
  | .stem t => gac14LitW t + 9
  | .fork a b => gac14LitW a + gac14LitW b + 17

theorem gac14Lit_run (P : List Tree.FO) (env : List Tree) : ∀ t,
    ∃ k, Tree.gcRunC P env (gac14Lit t) t k (gac14LitW t)
  | .leaf => ⟨_, .leaf⟩
  | .stem t => by obtain ⟨k,h⟩ := gac14Lit_run P env t; exact ⟨_,.stem h⟩
  | .fork a b => by
    obtain ⟨ka,ha⟩ := gac14Lit_run P env a
    obtain ⟨kb,hb⟩ := gac14Lit_run P env b
    exact ⟨_,.fork ha hb⟩

/-- Existing calls keep their indices and exact weights when functions append. -/
theorem gac14Run_append {P : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r : Tree} {k N : Nat} (h : Tree.gcRunC P env e r k N) (Q : List Tree.FO) :
    Tree.gcRunC (P++Q) env e r k N := by
  induction h with
  | var hi => exact .var hi
  | leaf => exact .leaf
  | stem h ih => exact .stem ih
  | fork h1 h2 ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf h1 h2 ih1 ih2 => exact .caseLeaf ih1 ih2
  | caseStem h1 h2 ih1 ih2 => exact .caseStem ih1 ih2
  | caseFork h1 h2 ih1 ih2 => exact .caseFork ih1 ih2
  | call h1 hf h2 ih1 ih2 =>
    apply Tree.gcRunC.call ih1 _ ih2
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf).1]
    exact hf

/-- Function 4: truncated subtraction of two unary naturals. -/
def gac14SubF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.var 1)
      (.case (.var 2) .leaf
        (.call 4 (.fork (.var 0) (.var 1))) .leaf) .leaf)

/-- Function 5: decode a canonical raw interpreter observation. -/
def gac14DecodeF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.fork (.var 1) (.call 4 (.fork (.var 3) (.var 0)))))

def gac14ObsProg : List Tree.FO := garProg ++ [gac14SubF, gac14DecodeF]

def gac14SubW : Nat → Nat → Nat
  | _, 0 => 516
  | 0, _+1 => 661
  | a+1, b+1 => 996 + gac14SubW a b

theorem gac14Sub_run : ∀ a b : Nat,
    ∃ k, Tree.gcRunC gac14ObsProg [.fork (Tree.num a) (Tree.num b)] gac14SubF
      (Tree.num (a-b)) k (gac14SubW a b)
  | a, 0 => by
    simp only [Nat.sub_zero, Tree.num]
    exact garMk (by repeat gar_nav) (by simp [gac14SubW])
  | 0, b+1 => by
    simp only [Nat.zero_sub, Tree.num]
    exact garMk (by repeat gar_nav) (by simp [gac14SubW])
  | a+1, b+1 => by
    simp only [Nat.succ_sub_succ_eq_sub, Tree.num]
    obtain ⟨k,h⟩ := gac14Sub_run a b
    exact garMk (by
      repeat gar_nav
      gar_call h
      repeat gar_nav)
      (by simp only [gac14SubW]; omega)

theorem gac14SubW_le : ∀ a b : Nat, gac14SubW a b ≤ 1096*(b+1)
  | _, 0 => by simp [gac14SubW]
  | 0, b+1 => by simp only [gac14SubW]; omega
  | a+1, b+1 => by have h := gac14SubW_le a b; simp only [gac14SubW]; omega

def gac14RawCode (b : Nat) : Option (Tree × Nat) → Tree
  | none => .leaf
  | some (r,j) => .fork r (Tree.num (b-j))

def gac14Unary : Tree → Nat
  | .stem t => gac14Unary t + 1
  | _ => 0

theorem gac14Unary_num : ∀ j, gac14Unary (Tree.num j) = j
  | 0 => rfl
  | j+1 => by simp [Tree.num, gac14Unary, gac14Unary_num j]

/-- Pure decoder used to state exact observation correctness. -/
def gac14Decode (b : Nat) : Tree → Option (Tree × Nat)
  | .fork r rest => some (r, b-gac14Unary rest)
  | _ => none

theorem gac14Decode_hit (b j : Nat) (r : Tree) (hj : j ≤ b) :
    gac14Decode b (gac14RawCode b (some (r,j))) = some (r,j) := by
  simp only [gac14Decode, gac14RawCode, gac14Unary_num]
  congr 2
  omega

def gac14DecodeW (b : Nat) : Option (Tree × Nat) → Nat
  | none => 486
  | some (_,j) => gac14SubW b (b-j) + 1192

theorem gac14Decode_timeout (b : Nat) :
    ∃ k, Tree.gcRunC gac14ObsProg [.fork (Tree.num b) .leaf] gac14DecodeF .leaf k 486 :=
  garMk (by repeat gar_nav) (by rfl)

theorem gac14Decode_run {b j : Nat} {r : Tree} (hj : j ≤ b) :
    ∃ k, Tree.gcRunC gac14ObsProg [.fork (Tree.num b) (gac14RawCode b (some (r,j)))]
      gac14DecodeF (gac14ObsCode (some (r,j))) k (gac14DecodeW b (some (r,j))) := by
  simp only [gac14RawCode, gac14ObsCode]
  obtain ⟨k,h⟩ := gac14Sub_run b (b-j)
  rw [show b-(b-j)=j by omega] at h
  exact garMk (by
      repeat gar_nav
      gar_call h
      repeat gar_nav)
    (by simp only [gac14DecodeW]; omega)

/-- Success gives exact remaining fuel and a strict charge lower bound. -/
theorem gac14Sim_hit {A Y r : Tree} {b j : Nat} (h : Tree.EvalC Y A r j) (hj : j ≤ b) :
    ∃ k N, Tree.gcRunC gac14ObsProg [.fork (Tree.num b) (.fork Y A)] garSimF
      (gac14RawCode b (some (r,j))) k N ∧ j < N ∧ N ≤ 4000*j := by
  obtain ⟨k,N,hs,hl,hu⟩ := garSim_ok h (b-j)
  rw [show b-j+j=b by omega] at hs
  exact ⟨k,N,gac14Run_append hs _,hl,hu⟩

/-- Timeout burns the entire budget, even if the opponent never halts. -/
theorem gac14Sim_timeout (A Y : Tree) (b : Nat)
    (h : ∀ r j, Tree.EvalC Y A r j → b < j) :
    ∃ k N, Tree.gcRunC gac14ObsProg [.fork (Tree.num b) (.fork Y A)] garSimF .leaf k N ∧
      b < N ∧ N ≤ 4000*(b+1) := by
  obtain ⟨k,N,hs,hl,hu⟩ := garSim_fail b Y A h
  exact ⟨k,N,gac14Run_append hs _,hl,hu⟩

end Gat
end TreeCalculus

/-
# Native producer-input preparation, with no prebuilt diagonal endpoint

Input is only (raw m numeral, raw k numeral, psi,
actual supplied hypothesis certificate). The algorithm normalizes numerals,
computes the grade, constructs the literal diagonal program and both old
witnesses, computes j from their stored trees, and serializes grpLobInput.

Not proved here: old-S1 licensing, physical byte copying/allocation, proof
search, or runtime fitting the proof-storage budget. Counted execution and
composition with the frozen assembler are in the following new modules.
-/
import TreeCalculus.GatRefusalPushAssemble

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Bit depth ignores fork-left payloads; normalize before using it as B(k). -/
def grpBitDepth : Tree → Nat
  | .leaf => 0
  | .stem u => grpBitDepth u+1
  | .fork _ u => grpBitDepth u+1

def grpBitBound : Tree → Tree
  | .leaf => .stem .leaf
  | .stem u => gpwInc (gpwInc (grpBitBound u))
  | .fork _ u => gpwInc (gpwInc (grpBitBound u))

theorem grpBitDepth_Nf : ∀ f n, grpBitDepth (gpwNf f n) = gpwLenf f n := by
  intro f
  induction f with
  | zero => intro n; rfl
  | succ f ih =>
    intro n
    by_cases hz : n = 0
    · subst n; simp [gpwNf, gpwLenf, grpBitDepth]
    · by_cases ho : n%2 = 1
      · simp only [gpwNf, gpwLenf, gpwIfF hz, gpwIfT ho, grpBitDepth, ih]
      · simp only [gpwNf, gpwLenf, gpwIfF hz, gpwIfF ho, grpBitDepth, ih]

theorem grpBitBound_val (t : Tree) : gpwVal (grpBitBound t) = 2*grpBitDepth t+1 := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [grpBitBound, gpwInc_val, grpBitDepth, ih]; omega
  | fork a t ia ih => simp only [grpBitBound, gpwInc_val, grpBitDepth, ih]; omega

theorem grpBitBound_canon (t : Tree) :
    gpwVal (grpBitBound (r15RefCanon t)) = gpwB (gpwVal t) := by
  rw [grpBitBound_val, r15RefCanon_eq]
  exact congrArg (fun n => 2*n+1) (grpBitDepth_Nf _ _)

/-- Binary multiplication by the second raw numeral. Every addition is real
old arithmetic; even leading-zero/ignored-payload inputs have a total meaning. -/
def grpBinaryMul (x : Tree) : Tree → Tree
  | .leaf => .leaf
  | .stem n => gpwAdd x (.fork .leaf (grpBinaryMul x n))
  | .fork _ n => .fork .leaf (grpBinaryMul x n)

theorem grpBinaryMul_val (x : Tree) (n : Tree) :
    gpwVal (grpBinaryMul x n) = gpwVal x*gpwVal n := by
  induction n with
  | leaf => simp [grpBinaryMul, gpwVal]
  | stem n ih =>
    simp [grpBinaryMul, gpwAdd_val, gpwVal, ih, Nat.mul_add, Nat.mul_comm,
      Nat.mul_left_comm, Nat.add_comm]
  | fork a n ia ih =>
    simp [grpBinaryMul, gpwVal, ih, Nat.mul_left_comm]

/-- No host Nat arithmetic is used to produce the output numeral. -/
def grpGradeRaw (mN kN psi : Tree) : Tree :=
  gpwAdd (gpwAdd (gpwAdd (r15RefCanon mN)
    (grpBinaryMul (gpwSizeB psi) (gpwN 700)))
    (grpBinaryMul (grpBitBound (r15RefCanon kN)) (gpwN 800))) (gpwN 20000)

def grpGradeNumeral (mN kN psi : Tree) : Tree := r15RefCanon (grpGradeRaw mN kN psi)

theorem grpGradeNumeral_eq (mN kN psi : Tree) :
    grpGradeNumeral mN kN psi = gpwN (grpLobGrade (gpwVal mN) (gpwVal kN) psi) := by
  rw [grpGradeNumeral, r15RefCanon_eq]
  congr 1
  simp only [grpGradeRaw, gpwAdd_val, grpBinaryMul_val, gpwSizeB_val,
    r15RefCanon_val, grpBitBound_canon, gpwVal_N, grpLobGrade]
  omega

/-- Bracket abstraction of gpvMkF, written as its literal serialized closure.
Its two arguments are closure trees, not external semantic assumptions. -/
def grpClosureFork (p q : Tree) : Tree :=
  .fork (.stem (.fork (.stem (.fork .leaf .leaf)) p)) q

/-- The exact closure of gpwDiagBody, built from just aN and psi. -/
def grpDiagonalTree (aN psi : Tree) : Tree :=
  let I := Tree.fork (.stem (.stem .leaf)) .leaf
  grpClosureFork (.fork .leaf .leaf)
    (grpClosureFork
      (grpClosureFork (.fork .leaf (.stem (.stem .leaf)))
        (grpClosureFork (.fork .leaf aN) (grpClosureFork I I)))
      (.fork .leaf psi))

theorem grpDiagonalTree_eq (a : Nat) (psi : Tree) :
    grpDiagonalTree (gpwN a) psi = gpwDiagA a psi := by
  rfl

def grpDiagonalLam (aN psi D : Tree) : Tree := gpwImp (gpwBox aN D D) psi

def grpForwardFrom (aN psi D : Tree) : Tree :=
  let lam := grpDiagonalLam aN psi D
  grpOldSuffix (gpwQ aN lam) (gpwBox aN D D) psi
    (gpwPBc aN (Tree.num 1) (.fork .leaf lam) .leaf (Tree.num 37) D D)

def grpBackwardFrom (aN psi D : Tree) : Tree :=
  let lam := grpDiagonalLam aN psi D
  grpOldSuffix (gpwBox aN D D) (gpwQ aN lam) psi
    (gpwPBc aN (Tree.num 37) D D (Tree.num 1) (.fork .leaf lam) .leaf)

theorem grpForwardFrom_eq (a : Nat) (psi : Tree) :
    grpForwardFrom (gpwN a) psi (grpDiagonalTree (gpwN a) psi) = grpDiagForward a psi := rfl

theorem grpBackwardFrom_eq (a : Nat) (psi : Tree) :
    grpBackwardFrom (gpwN a) psi (grpDiagonalTree (gpwN a) psi) = grpDiagBackward a psi := rfl

/-- The three additions computing the actual stored-witness delta are charged
in PrepareCost. Canonicalization makes the endpoint literally gpwN j. -/
def grpJRaw (aN f : Tree) : Tree :=
  gpwAdd (gpwAdd (gpwAdd aN (gpwSizeB f)) (gpwSizeB aN)) gpwSeven

def grpJNumeral (aN f : Tree) : Tree := r15RefCanon (grpJRaw aN f)

theorem grpJNumeral_eq (a : Nat) (f : Tree) :
    grpJNumeral (gpwN a) f = gpwN (a+f.size+(gpwN a).size+7) := by
  simp only [grpJNumeral, r15RefCanon_eq, grpJRaw, gpwAdd_val, gpwSizeB_val,
    gpwVal_N, gpwSeven, gpwVal]

def grpPrepareFinish (aN kN lam psi h f b : Tree) : Tree :=
  grpProduceInput aN kN (grpJNumeral aN f) lam psi h f b

def grpPrepareWitnesses (aN kN psi h D : Tree) : Tree :=
  grpPrepareFinish aN kN (grpDiagonalLam aN psi D) psi h
    (grpForwardFrom aN psi D) (grpBackwardFrom aN psi D)

def grpPrepareDiagonal (aN kN psi h : Tree) : Tree :=
  grpPrepareWitnesses aN kN psi h (grpDiagonalTree aN psi)

/-- Minimal wire input. No diagonal, reflection endpoint, f/b proof, j numeral,
or completed output certificate is supplied as a shortcut. h is the actual
hypothesis certificate on which the Lob transformer is meant to operate. -/
def grpPreparationSeed (mN kN psi h : Tree) : Tree :=
  .fork mN (.fork kN (.fork psi h))

def grpPrepare : Tree → Tree
  | .fork mN (.fork kN (.fork psi h)) =>
      grpPrepareDiagonal (grpGradeNumeral mN kN psi) (r15RefCanon kN) psi h
  | _ => .leaf

theorem grpPreparationSeed_size (mN kN psi h : Tree) :
    (grpPreparationSeed mN kN psi h).size = mN.size+kN.size+psi.size+h.size+3 := by
  simp only [grpPreparationSeed, Tree.size]
  omega

/-- Exact frozen-input equality on EVERY raw pair of numerals. This is
independent of whether h checks, and does not assume a desired endpoint. -/
theorem grpPrepare_eq (mN kN psi h : Tree) :
    grpPrepare (grpPreparationSeed mN kN psi h) =
      grpLobInput (gpwVal mN) (gpwVal kN) psi h := by
  simp only [grpPrepare, grpPreparationSeed, grpGradeNumeral_eq, r15RefCanon_eq,
    grpPrepareDiagonal, grpPrepareWitnesses, grpForwardFrom_eq, grpBackwardFrom_eq,
    grpPrepareFinish, grpJNumeral_eq]
  rfl

end Gat
end TreeCalculus

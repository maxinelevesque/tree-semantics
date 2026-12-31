/-
# Charging literal compilation in the representation ledger

These bounds concern the actual `comp`, `bodyT`, `fxCompile` and `fxEntry`,
including unary variable/call indices. They do not expand callees at call
sites. `rppCompiler_entry_size` bounds literal compiled code in the serialized
FO bodies, and specializes directly to the baseline generated word-machine
program. This complements the fixed-source descriptor-emission mass ledger.

Not proved here. These output-size bounds do not price the host compiler's
execution, source-certificate assembly or a runtime source-taking compiler.
The mass is for the generated FO bodies, not merely machine state count.
-/
import TreeCalculus.ReflPolyUniformEncoding

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem rppNth_size (i : Nat) : (nthT i).size ≤ 1000 * (i+1) := by
  have hf : fstT.size ≤ 100 := by decide +kernel
  have hs : sndT.size ≤ 100 := by decide +kernel
  induction i with
  | zero => simp only [nthT]; omega
  | succ i ih =>
    simp only [nthT, Expr.lam, size, Nat.mul_add, Nat.mul_one]
    omega

theorem rppCompiler_comp_size (e : FO) :
    (comp e).size ≤ 1000000 * (rpu14FoCode e).size := by
  have hf : fstT.size ≤ 100 := by decide +kernel
  have hs : sndT.size ≤ 100 := by decide +kernel
  induction e with
  | var i =>
    have hi := rppNth_size i
    simp only [comp, Expr.lam, rpu14FoCode, rpu14Num_size, size, Nat.mul_add, Nat.mul_one]
    omega
  | leaf => decide +kernel
  | stem e ih =>
    simp only [comp, Expr.lam, rpu14FoCode, rpu14Num_size, size, Nat.mul_add, Nat.mul_one]
    omega
  | fork a b ia ib =>
    simp only [comp, Expr.lam, rpu14FoCode, rpu14Num_size, size, Nat.mul_add, Nat.mul_one]
    omega
  | case e a b c ie ia ib ic =>
    simp only [comp, branch1, branch2, Expr.lam, Expr.abs, Expr.tri,
      rpu14FoCode, rpu14Num_size, size, Nat.mul_add, Nat.mul_one]
    omega
  | call f e ih =>
    simp only [comp, Expr.lam, rpu14FoCode, rpu14Num_size, size, Nat.mul_add, Nat.mul_one]
    omega

theorem rppCompiler_body_size (e : FO) :
    (bodyT e).size ≤ 1000000 * (rpu14FoCode e).size + 1000 := by
  have h := rppCompiler_comp_size e
  simp only [bodyT, Expr.lam, Expr.abs, size]
  omega

def rppProgramMass : List FO → Nat
  | [] => 1
  | e :: es => (rpu14FoCode e).size + 1 + rppProgramMass es

theorem rppCompiler_sel_size (P : List FO) :
    (sel P).size ≤ 2000000 * rppProgramMass P := by
  induction P with
  | nil => simp [sel, rppProgramMass, size]
  | cons e P ih =>
    have he := rppCompiler_body_size e
    simp only [sel, rppProgramMass, size, Nat.mul_add, Nat.mul_one]
    omega

theorem rppCompiler_compile_size (P : List FO) :
    (fxCompile P).size ≤ 200000000 * rppProgramMass P + 10000 := by
  have h := rpu14Compile_size P
  have hs := Nat.mul_le_mul_left 100 (rppCompiler_sel_size P)
  omega

theorem rppCompiler_entry_size (P : List FO) (f : Nat) (body : FO) (hb : P[f]? = some body) :
    (fxEntry P f).size ≤ 200000000 * rppProgramMass P +
      1000000 * (rpu14FoCode body).size + 10100 := by
  have he := rpu14Entry_size P f body hb
  have hc := rppCompiler_compile_size P
  have hbsize := rppCompiler_comp_size body
  omega

theorem rppMachine_compiled_size (M : Rpc14WordMachine) (C d : Nat) :
    (rpc14MachineTree M C d).size ≤
      200000000 * rppProgramMass (rptProg (rpc14MachineEntryDefs M C d)) +
      1000000 * (rpu14FoCode
        ((RptDef.plain (rpc14MachineEntryFO M (rpc14MachineLengthEntry (rpc14MachineStepDefs M))
          (rpc14MachineClockEntry (rpc14MachineRunBase M) C d) (rpc14MachineIterEntry M C d))).body
          (rpc14MachineEntryIndex M C d))).size + 10100 :=
  rppCompiler_entry_size _ _ _ (rpc14MachineProg_last (rpc14MachineIterDefs M C d) _)

end Tree
end TreeCalculus

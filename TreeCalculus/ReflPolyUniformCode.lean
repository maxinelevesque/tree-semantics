/-
# Literal source codes for a resource-described own-tier interpreter

**`rpu14FoDecode_code`** and **`rpu14DefsDecode_code`** prove exact decoding
of every FO expression and every checked-language definition table, including
calls, structural folds and all descent modes. Indices remain unary data;
callees are not expanded into their call sites. **`rpu14NumDecode_num`**
records strict unary allowance decoding, rejecting nonnumeral branches.

Not proved here. This codec alone is not an accepted interpreter, a resource
checker, a clock generator, or a strictness theorem. Those must consume these
literal normal-input codes and charge the complete encoded table and padding.
-/
import TreeCalculus.ReflPolyMachineCorrect

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rpu14NumDecode : Tree → Option Nat
  | leaf => some 0
  | stem t => (rpu14NumDecode t).map Nat.succ
  | fork _ _ => none

@[simp] theorem rpu14NumDecode_num (n : Nat) : rpu14NumDecode (num n)=some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num,rpu14NumDecode,ih,Option.map_some]

def rpu14FoCode : FO → Tree
  | .var i => fork (num 0) (num i)
  | .leaf => fork (num 1) leaf
  | .stem e => fork (num 2) (rpu14FoCode e)
  | .fork a b => fork (num 3) (fork (rpu14FoCode a) (rpu14FoCode b))
  | .case e a b c => fork (num 4)
      (fork (rpu14FoCode e) (fork (rpu14FoCode a) (fork (rpu14FoCode b) (rpu14FoCode c))))
  | .call f e => fork (num 5) (fork (num f) (rpu14FoCode e))

def rpu14FoDecode : Tree → Option FO
  | fork leaf i => (rpu14NumDecode i).map FO.var
  | fork (stem leaf) leaf => some .leaf
  | fork (stem (stem leaf)) e => (rpu14FoDecode e).map FO.stem
  | fork (stem (stem (stem leaf))) (fork a b) => do
      return .fork (← rpu14FoDecode a) (← rpu14FoDecode b)
  | fork (stem (stem (stem (stem leaf)))) (fork e (fork a (fork b c))) => do
      return .case (← rpu14FoDecode e) (← rpu14FoDecode a) (← rpu14FoDecode b) (← rpu14FoDecode c)
  | fork (stem (stem (stem (stem (stem leaf))))) (fork f e) => do
      return .call (← rpu14NumDecode f) (← rpu14FoDecode e)
  | _ => none
termination_by t => t.size
decreasing_by all_goals simp_all only [size] <;> omega

@[simp] theorem rpu14FoDecode_code (e : FO) : rpu14FoDecode (rpu14FoCode e)=some e := by
  induction e <;> simp_all [rpu14FoCode,rpu14FoDecode,num]

def rpu14ModeCode : RptMode → Tree
  | .keep => leaf
  | .fst => stem leaf
  | .snd => stem (stem leaf)

def rpu14ModeDecode : Tree → Option RptMode
  | leaf => some .keep
  | stem leaf => some .fst
  | stem (stem leaf) => some .snd
  | _ => none

@[simp] theorem rpu14ModeDecode_code (m : RptMode) : rpu14ModeDecode (rpu14ModeCode m)=some m := by
  cases m <;> rfl

def rpu14DefCode : RptDef → Tree
  | .plain e => fork leaf (rpu14FoCode e)
  | .fold a b c ms ml mr => fork (stem leaf)
      (fork (num a) (fork (num b) (fork (num c)
        (fork (rpu14ModeCode ms) (fork (rpu14ModeCode ml) (rpu14ModeCode mr))))))

def rpu14DefDecode : Tree → Option RptDef
  | fork leaf e => (rpu14FoDecode e).map RptDef.plain
  | fork (stem leaf) (fork a (fork b (fork c (fork ms (fork ml mr))))) => do
      return .fold (← rpu14NumDecode a) (← rpu14NumDecode b) (← rpu14NumDecode c)
        (← rpu14ModeDecode ms) (← rpu14ModeDecode ml) (← rpu14ModeDecode mr)
  | _ => none

@[simp] theorem rpu14DefDecode_code (d : RptDef) : rpu14DefDecode (rpu14DefCode d)=some d := by
  cases d <;> simp [rpu14DefCode,rpu14DefDecode]

def rpu14DefsCode : List RptDef → Tree
  | [] => leaf
  | d::ds => fork (rpu14DefCode d) (rpu14DefsCode ds)

def rpu14DefsDecode : Tree → Option (List RptDef)
  | leaf => some []
  | stem _ => none
  | fork d ds => do return (← rpu14DefDecode d)::(← rpu14DefsDecode ds)

@[simp] theorem rpu14DefsDecode_code (ds : List RptDef) : rpu14DefsDecode (rpu14DefsCode ds)=some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [rpu14DefsCode,rpu14DefsDecode,ih]

theorem rpu14Num_size (n : Nat) : (num n).size=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num,size,ih]

/-- Exact source-table and unary resource fields, without uncharged host parameters. -/
def rpu14DescriptorCode (ds : List RptDef) (entry degree allowance : Nat) : Tree :=
  fork (rpu14DefsCode ds) (fork (num entry) (fork (num degree) (num allowance)))

theorem rpu14DescriptorCode_allowance (ds : List RptDef) (entry degree allowance : Nat) :
    allowance+1≤(rpu14DescriptorCode ds entry degree allowance).size := by
  simp only [rpu14DescriptorCode,size,rpu14Num_size]
  omega

end Tree
end TreeCalculus

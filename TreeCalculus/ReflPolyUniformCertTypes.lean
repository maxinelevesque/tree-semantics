/-
# Literal annotations for checked-source certificate claims

**`rpu14PolyDecode_code`**, **`rpu14SigDecode_code`**,
**`rpu14AnDecode_code`** and **`rpu14PeakDecode_code`** give exact round trips
for the complete polynomial, signature, context, safe-coefficient and computed
peak annotations. The whole source function table is represented by indices;
callee bodies are never expanded at a call site.

Not proved here. These typed annotation equations support finite rule
soundness; their host decoders are not executable validators passed to U_d.
-/
import TreeCalculus.ReflPolyUniformCertClaims
import TreeCalculus.ReflPolyUniformPeakComplete

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def rpu14PolyCode : RptPoly → Tree
  | .c k => fork leaf (num k)
  | .x => stem leaf
  | .add a b => fork (num 1) (fork (rpu14PolyCode a) (rpu14PolyCode b))
  | .mul a b => fork (num 2) (fork (rpu14PolyCode a) (rpu14PolyCode b))
  | .comp a b => fork (num 3) (fork (rpu14PolyCode a) (rpu14PolyCode b))

def rpu14PolyDecode : Tree → Option RptPoly
  | fork leaf k => (rpu14NumDecode k).map RptPoly.c
  | stem leaf => some .x
  | fork (stem leaf) (fork a b) => do return .add (←rpu14PolyDecode a) (←rpu14PolyDecode b)
  | fork (stem (stem leaf)) (fork a b) => do return .mul (←rpu14PolyDecode a) (←rpu14PolyDecode b)
  | fork (stem (stem (stem leaf))) (fork a b) => do return .comp (←rpu14PolyDecode a) (←rpu14PolyDecode b)
  | _ => none
termination_by t => t.size
decreasing_by all_goals simp_all only [size] <;> omega

theorem rpu14PolyDecode_code (p : RptPoly) : rpu14PolyDecode (rpu14PolyCode p)=some p := by
  induction p <;> simp_all [rpu14PolyCode,rpu14PolyDecode,num]

def rpu14TypedListDecode {α : Type} (decode : Tree → Option α) : Tree → Option (List α)
  | leaf => some []
  | fork (fork leaf a) rest => do return (←decode a)::(←rpu14TypedListDecode decode rest)
  | _ => none

theorem rpu14TypedListDecode_code {α : Type} (encode : α → Tree) (decode : Tree → Option α)
    (h : ∀ a, decode (encode a)=some a) (xs : List α) :
    rpu14TypedListDecode decode (rpu14FrameList (xs.map encode))=some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rpu14FrameList,rpu14TypedListDecode,h,ih]

def rpu14KindCode : RptK → Tree
  | .nrm => leaf
  | .sf => stem leaf
  | .no => stem (stem leaf)

def rpu14KindDecode : Tree → Option RptK
  | leaf => some .nrm
  | stem leaf => some .sf
  | stem (stem leaf) => some .no
  | _ => none

theorem rpu14KindDecode_code (k : RptK) : rpu14KindDecode (rpu14KindCode k)=some k := by cases k <;> rfl

def rpu14ContextCode (Γ : List RptK) : Tree := rpu14FrameList (Γ.map rpu14KindCode)
def rpu14ContextDecode : Tree → Option (List RptK) := rpu14TypedListDecode rpu14KindDecode

def rpu14VectorCode (cs : List Nat) : Tree := rpu14FrameList (cs.map num)
def rpu14VectorDecode : Tree → Option (List Nat) := rpu14TypedListDecode rpu14NumDecode

theorem rpu14ContextDecode_code (Γ : List RptK) : rpu14ContextDecode (rpu14ContextCode Γ)=some Γ :=
  rpu14TypedListDecode_code _ _ rpu14KindDecode_code Γ

theorem rpu14VectorDecode_code (cs : List Nat) : rpu14VectorDecode (rpu14VectorCode cs)=some cs :=
  rpu14TypedListDecode_code _ _ rpu14NumDecode_num cs

def rpu14SigCode (σ : RptSig) : Tree := rpu14FrameList [rpu14PolyCode σ.st,rpu14PolyCode σ.sz,num σ.c]

def rpu14SigDecode (t : Tree) : Option RptSig := do
  let fields ← rpu14FrameDecode t
  match fields with
  | [st,sz,c] => return ⟨←rpu14PolyDecode st,←rpu14PolyDecode sz,←rpu14NumDecode c⟩
  | _ => none

theorem rpu14SigDecode_code (σ : RptSig) : rpu14SigDecode (rpu14SigCode σ)=some σ := by
  simp [rpu14SigCode,rpu14SigDecode,rpu14FrameDecode_list,rpu14PolyDecode_code]

def rpu14SigsCode (σs : List RptSig) : Tree := rpu14FrameList (σs.map rpu14SigCode)
def rpu14SigsDecode : Tree → Option (List RptSig) := rpu14TypedListDecode rpu14SigDecode

theorem rpu14SigsDecode_code (σs : List RptSig) : rpu14SigsDecode (rpu14SigsCode σs)=some σs :=
  rpu14TypedListDecode_code _ _ rpu14SigDecode_code σs

def rpu14AnCode (st sz : RptPoly) (cs : List Nat) : Tree :=
  rpu14FrameList [rpu14PolyCode st,rpu14PolyCode sz,rpu14VectorCode cs]

def rpu14AnDecode (t : Tree) : Option (RptPoly × RptPoly × List Nat) := do
  let fields ← rpu14FrameDecode t
  match fields with
  | [st,sz,cs] => return (←rpu14PolyDecode st,←rpu14PolyDecode sz,←rpu14VectorDecode cs)
  | _ => none

theorem rpu14AnDecode_code (st sz : RptPoly) (cs : List Nat) :
    rpu14AnDecode (rpu14AnCode st sz cs)=some (st,sz,cs) := by
  simp [rpu14AnCode,rpu14AnDecode,rpu14FrameDecode_list,rpu14PolyDecode_code,rpu14VectorDecode_code]

def rpu14PeakCode (p : Rpu14PeakSig) : Tree := rpu14FrameList [rpu14PolyCode p.normal,num p.safe]

def rpu14PeakDecode (t : Tree) : Option Rpu14PeakSig := do
  let fields ← rpu14FrameDecode t
  match fields with
  | [pn,pc] => return ⟨←rpu14PolyDecode pn,←rpu14NumDecode pc⟩
  | _ => none

theorem rpu14PeakDecode_code (p : Rpu14PeakSig) : rpu14PeakDecode (rpu14PeakCode p)=some p := by
  simp [rpu14PeakCode,rpu14PeakDecode,rpu14FrameDecode_list,rpu14PolyDecode_code]

def rpu14PeaksCode (ps : List Rpu14PeakSig) : Tree := rpu14FrameList (ps.map rpu14PeakCode)
def rpu14PeaksDecode : Tree → Option (List Rpu14PeakSig) := rpu14TypedListDecode rpu14PeakDecode

theorem rpu14PeaksDecode_code (ps : List Rpu14PeakSig) : rpu14PeaksDecode (rpu14PeaksCode ps)=some ps :=
  rpu14TypedListDecode_code _ _ rpu14PeakDecode_code ps

end Tree
end TreeCalculus

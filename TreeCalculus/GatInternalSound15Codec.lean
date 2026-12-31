/-
# Finite presentation and model-program tree codecs

These total decoders inspect the actual native GAT tree encodings. Both
finite presentations and finite lists of model-program terms have proved
round trips, with malformed-shape controls. The model entries are syntax;
their internal function typing is separately checked/derived in the
soundness modules. Decoding does not assume model validity or soundness.

Not proved here. A compiled and priced tree implementation of these new
decoders, or an internal interpreter of arbitrary encoded model programs.
The codecs do not infer program totality from raw syntax.
-/
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

def r15SoundDecodeNat : Tree → Option Nat
  | .leaf => some 0
  | .stem t => (r15SoundDecodeNat t).map (· + 1)
  | .fork _ _ => none

theorem r15SoundDecodeNat_num : ∀ n, r15SoundDecodeNat (Tree.num n) = some n
  | 0 => rfl
  | n + 1 => by simp [Tree.num, r15SoundDecodeNat, r15SoundDecodeNat_num n]

mutual
def r15SoundDecodeTm : Tree → Option Tm
  | .leaf => none
  | .stem n => (r15SoundDecodeNat n).map Tm.var
  | .fork f ts => do
    let k ← r15SoundDecodeNat f
    let args ← r15SoundDecodeTms ts
    pure (.op k args)
def r15SoundDecodeTms : Tree → Option (List Tm)
  | .leaf => some []
  | .stem _ => none
  | .fork t ts => do
    let head ← r15SoundDecodeTm t
    let tail ← r15SoundDecodeTms ts
    pure (head :: tail)
end

mutual
theorem r15SoundDecodeTm_code : ∀ t, r15SoundDecodeTm (gtTm t) = some t
  | .var i => by simp [gtTm, r15SoundDecodeTm, r15SoundDecodeNat_num]
  | .op f ts => by simp [gtTm, r15SoundDecodeTm, r15SoundDecodeNat_num, r15SoundDecodeTms_code ts]
theorem r15SoundDecodeTms_code : ∀ ts, r15SoundDecodeTms (gtTms ts) = some ts
  | [] => rfl
  | t :: ts => by simp [gtTms, r15SoundDecodeTms, r15SoundDecodeTm_code t, r15SoundDecodeTms_code ts]
end

def r15SoundDecodeSrt : Tree → Option Srt
  | .fork f ts => do
    let k ← r15SoundDecodeNat f
    let args ← r15SoundDecodeTms ts
    pure ⟨k, args⟩
  | _ => none

def r15SoundDecodeCtx : Tree → Option Ctx
  | .leaf => some []
  | .fork A Γ => do
    let head ← r15SoundDecodeSrt A
    let tail ← r15SoundDecodeCtx Γ
    pure (head :: tail)
  | .stem _ => none

theorem r15SoundDecodeSrt_code (A : Srt) : r15SoundDecodeSrt (gtSrt A) = some A := by
  cases A
  simp [gtSrt, r15SoundDecodeSrt, r15SoundDecodeNat_num, r15SoundDecodeTms_code]

theorem r15SoundDecodeCtx_code (Γ : Ctx) : r15SoundDecodeCtx (gtCtx Γ) = some Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    change ((r15SoundDecodeSrt (gtSrt A)).bind fun B =>
      (r15SoundDecodeCtx (gtCtx Γ)).bind fun Δ => some (B :: Δ)) = some (A :: Γ)
    simp [r15SoundDecodeSrt_code, ih]

def r15SoundDecodeDecl : Tree → Option Decl
  | .fork tag body => do
    let k ← r15SoundDecodeNat tag
    match k, body with
    | 0, Γ => return .sort (← r15SoundDecodeCtx Γ)
    | 1, .fork Γ A => return .op (← r15SoundDecodeCtx Γ) (← r15SoundDecodeSrt A)
    | 2, .fork Γ (.fork l (.fork r A)) =>
      return .ax (← r15SoundDecodeCtx Γ) (← r15SoundDecodeTm l) (← r15SoundDecodeTm r) (← r15SoundDecodeSrt A)
    | 3, .fork Γ (.fork A B) => return .sortAx (← r15SoundDecodeCtx Γ) (← r15SoundDecodeSrt A) (← r15SoundDecodeSrt B)
    | _, _ => none
  | _ => none

def r15SoundDecodePres : Tree → Option Pres
  | .leaf => some []
  | .fork D P => do
    let head ← r15SoundDecodeDecl D
    let tail ← r15SoundDecodePres P
    pure (head :: tail)
  | .stem _ => none

theorem r15SoundDecodeDecl_code (D : Decl) : r15SoundDecodeDecl (gtDecl D) = some D := by
  cases D <;> simp [gtDecl, r15SoundDecodeDecl, r15SoundDecodeNat_num,
    r15SoundDecodeCtx_code, r15SoundDecodeSrt_code, r15SoundDecodeTm_code]

theorem r15SoundDecodePres_code (P : Pres) : r15SoundDecodePres (gtPres P) = some P := by
  induction P with
  | nil => rfl
  | cons D P ih =>
    change ((r15SoundDecodeDecl (gtDecl D)).bind fun E =>
      (r15SoundDecodePres (gtPres P)).bind fun Q => some (E :: Q)) = some (D :: P)
    simp [r15SoundDecodeDecl_code, ih]

def r15SoundModelTree (fs : List Tm) : Tree := gtTms fs

theorem r15SoundModelTree_roundtrip (fs : List Tm) :
    r15SoundDecodeTms (r15SoundModelTree fs) = some fs := r15SoundDecodeTms_code fs

theorem r15SoundDecodePres_malformed : r15SoundDecodePres (.stem .leaf) = none := rfl
theorem r15SoundDecodeModel_malformed : r15SoundDecodeTms (.stem .leaf) = none := rfl
theorem r15SoundDecodeTm_malformed : r15SoundDecodeTm .leaf = none := rfl

end Gat
end TreeCalculus

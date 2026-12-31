/-
# N5 lane 2: executed raw-tree recognizers for the term and sort codecs

Toward RawPeer review R1 finding RP1. This is ONE substantive codec
PREREQUISITE for a `gtDeriv` image recognizer, not the full recognizer.

## Inspection of the accepted codecs (GatTree)

`gtDeriv` encodes each of the 21 rules as `fork (num tag) payload`. The
payload shapes are:

| Tags | Payload |
|---|---|
| 0 | `leaf` |
| 2, 3, 4, 6, 7, 10, 12, 13, 15, 17, 19 | `D` |
| 1, 18, 20 | `fork D D` |
| 5, 9, 14 | `fork (gtSrt A) (fork D D)` |
| 8 | `fork (gtTm u) (fork D D)` |
| 11, 16 | `fork (num k) (fork (gtTms σ) D)` |

The non-derivation payload codecs are therefore exactly the numerals,
`gtTm`, `gtTms` and `gtSrt` (no `gtCtx` occurs inside `gtDeriv`), where:
- `gtTm (var i) = stem (num i)`;
- `gtTm (op f ts) = fork (num f) (gtTms ts)`;
- `gtTms` is a fork-list;
- `gtSrt A = fork (num A.sym) (gtTms A.args)`.

## What this module provides

One first-order program `gfpdProg` (`Tree.FO`, compiled by the accepted
`Tree.fxEntry`) with total recognizers:
- `num` (index 0);
- `gtTm` (index 1) and `gtTms` (index 2), mutually recursive;
- `gtSrt` (index 3).
They are combined with an executed Boolean AND (index 4).

For EVERY raw tree `t`:
- `gfpd_num_run`, `gfpd_code_run`, `gfpd_srt_run`: an actual run returns
  `gtBool` of the host specification. That specification is used ONLY as a
  statement; the executed object is the program.
- `gfpd_tm_iff`, `gfpd_tms_iff`, `gfpd_srt_iff`, `gfpd_num_iff`: the
  specification is `true` EXACTLY on the codec images (soundness and
  completeness).
- `gfpd_tm_decides` and its siblings: the compiled entry tree returns `tt` iff
  `t` is an image. Every input has a run, and by `EvalC.det` that run returns
  either `tt` or `leaf`.
Malformed variable indices, operation symbols, list spines and sort shapes
are rejected exactly (`gfpd_controls`).

## Residual (not claimed)

- The `gtDeriv` recognizer itself is NOT here: tag dispatch over 21 rules,
  with recursive derivation sub-images. Its payload tests are exactly the
  recognizers above, plus recursion.
- There is no composition into RawPeer or PeerGate and no all-raw gate
  dichotomy. No `gxCheckT` call is involved.
- The returned-state envelope (RP2) is a separate obligation, not affected
  here.
- Counts are existential (`gnpEntry_exec`). EvalC only.

Imports only the compiled RawPeer (for `gfprIsNumB` and its lemmas). One
unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushRawPeer

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## The program -/

def gfpdTT : Tree.FO := .stem .leaf

/-- On `fork x y` with Boolean `x`: `leaf` if `x = leaf`, else `y`. -/
def gfpdAndF : Tree.FO := .case (.var 0) .leaf .leaf (.case (.var 1) .leaf (.var 1) .leaf)

def gfpdAnd (a b : Tree.FO) : Tree.FO := .call 4 (.fork a b)

def gfpdNumF : Tree.FO := .case (.var 0) gfpdTT (.call 0 (.var 0)) .leaf

def gfpdTmF : Tree.FO :=
  .case (.var 0) .leaf (.call 0 (.var 0)) (gfpdAnd (.call 0 (.var 1)) (.call 2 (.var 0)))

def gfpdTmsF : Tree.FO :=
  .case (.var 0) gfpdTT .leaf (gfpdAnd (.call 1 (.var 1)) (.call 2 (.var 0)))

def gfpdSrtF : Tree.FO :=
  .case (.var 0) .leaf .leaf (gfpdAnd (.call 0 (.var 1)) (.call 2 (.var 0)))

def gfpdProg : List Tree.FO := [gfpdNumF, gfpdTmF, gfpdTmsF, gfpdSrtF, gfpdAndF]

theorem gfpd_slot0 : gfpdProg[0]? = some gfpdNumF := rfl
theorem gfpd_slot1 : gfpdProg[1]? = some gfpdTmF := rfl
theorem gfpd_slot2 : gfpdProg[2]? = some gfpdTmsF := rfl
theorem gfpd_slot3 : gfpdProg[3]? = some gfpdSrtF := rfl
theorem gfpd_slot4 : gfpdProg[4]? = some gfpdAndF := rfl

/-! ## Host specifications (statements only) -/

/-- `true`: the term codec; `false`: the term-list codec. -/
def gfpdCodeB : Bool → Tree → Bool
  | true, .leaf => false
  | true, .stem x => gfprIsNumB x
  | true, .fork a b => gfprIsNumB a && gfpdCodeB false b
  | false, .leaf => true
  | false, .stem _ => false
  | false, .fork a b => gfpdCodeB true a && gfpdCodeB false b

def gfpdSrtB : Tree → Bool
  | .fork a b => gfprIsNumB a && gfpdCodeB false b
  | _ => false

/-! ## Every raw tree has a run returning the specification -/

theorem gfpd_and_run {env : List Tree} {a b : Tree.FO} {x y : Bool}
    (ha : Tree.Run gfpdProg env a (gtBool x)) (hb : Tree.Run gfpdProg env b (gtBool y)) :
    Tree.Run gfpdProg env (gfpdAnd a b) (gtBool (x && y)) := by
  apply Tree.Run.call (Tree.Run.fork ha hb) gfpd_slot4
  cases x
  · exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf)
  · exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.var rfl))

theorem gfpd_num_run (t : Tree) : Tree.Run gfpdProg [t] gfpdNumF (gtBool (gfprIsNumB t)) := by
  induction t with
  | leaf => exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.stem Tree.Run.leaf)
  | stem u ih => exact Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.call (Tree.Run.var rfl) gfpd_slot0 ih)
  | fork a b _ _ => exact Tree.Run.caseFork (Tree.Run.var rfl) Tree.Run.leaf

theorem gfpd_code_run (t : Tree) :
    Tree.Run gfpdProg [t] gfpdTmF (gtBool (gfpdCodeB true t)) ∧
      Tree.Run gfpdProg [t] gfpdTmsF (gtBool (gfpdCodeB false t)) := by
  induction t with
  | leaf =>
    exact ⟨Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf,
      Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.stem Tree.Run.leaf)⟩
  | stem u _ =>
    exact ⟨Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.call (Tree.Run.var rfl) gfpd_slot0 (gfpd_num_run u)),
      Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf⟩
  | fork a b iha ihb =>
    exact ⟨Tree.Run.caseFork (Tree.Run.var rfl)
        (gfpd_and_run (Tree.Run.call (Tree.Run.var rfl) gfpd_slot0 (gfpd_num_run a))
          (Tree.Run.call (Tree.Run.var rfl) gfpd_slot2 ihb.2)),
      Tree.Run.caseFork (Tree.Run.var rfl)
        (gfpd_and_run (Tree.Run.call (Tree.Run.var rfl) gfpd_slot1 iha.1)
          (Tree.Run.call (Tree.Run.var rfl) gfpd_slot2 ihb.2))⟩

theorem gfpd_srt_run (t : Tree) : Tree.Run gfpdProg [t] gfpdSrtF (gtBool (gfpdSrtB t)) := by
  cases t with
  | leaf => exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  | stem u => exact Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf
  | fork a b =>
    exact Tree.Run.caseFork (Tree.Run.var rfl)
      (gfpd_and_run (Tree.Run.call (Tree.Run.var rfl) gfpd_slot0 (gfpd_num_run a))
        (Tree.Run.call (Tree.Run.var rfl) gfpd_slot2 (gfpd_code_run b).2))

/-! ## The specification is exactly the codec image -/

theorem gfpd_code_sound (t : Tree) :
    (gfpdCodeB true t = true → ∃ x, t = gtTm x) ∧ (gfpdCodeB false t = true → ∃ xs, t = gtTms xs) := by
  induction t with
  | leaf => exact ⟨fun h => by simp [gfpdCodeB] at h, fun _ => ⟨[], rfl⟩⟩
  | stem u _ =>
    refine ⟨fun h => ?_, fun h => by simp [gfpdCodeB] at h⟩
    obtain ⟨n, rfl⟩ := gfpr_isnumB_sound u h
    exact ⟨.var n, rfl⟩
  | fork a b iha ihb =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change (gfprIsNumB a && gfpdCodeB false b) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨xs, rfl⟩ := ihb.2 h.2
      obtain ⟨n, rfl⟩ := gfpr_isnumB_sound a h.1
      exact ⟨.op n xs, rfl⟩
    · change (gfpdCodeB true a && gfpdCodeB false b) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨xs, rfl⟩ := ihb.2 h.2
      obtain ⟨x, rfl⟩ := iha.1 h.1
      exact ⟨x :: xs, rfl⟩

mutual
theorem gfpd_tm_complete : ∀ x : Tm, gfpdCodeB true (gtTm x) = true
  | .var i => by
    simp only [gtTm]
    exact gfpr_isnumB_num i
  | .op f ts => by
    simp only [gtTm]
    show (gfprIsNumB (Tree.num f) && gfpdCodeB false (gtTms ts)) = true
    rw [gfpr_isnumB_num, gfpd_tms_complete ts]
    try rfl
theorem gfpd_tms_complete : ∀ xs : List Tm, gfpdCodeB false (gtTms xs) = true
  | [] => rfl
  | t :: ts => by
    simp only [gtTms]
    show (gfpdCodeB true (gtTm t) && gfpdCodeB false (gtTms ts)) = true
    rw [gfpd_tm_complete t, gfpd_tms_complete ts]
    try rfl
end

theorem gfpd_num_iff (t : Tree) : gfprIsNumB t = true ↔ ∃ n, t = Tree.num n :=
  ⟨gfpr_isnumB_sound t, by rintro ⟨n, rfl⟩; exact gfpr_isnumB_num n⟩

theorem gfpd_tm_iff (t : Tree) : gfpdCodeB true t = true ↔ ∃ x, t = gtTm x :=
  ⟨(gfpd_code_sound t).1, by rintro ⟨x, rfl⟩; exact gfpd_tm_complete x⟩

theorem gfpd_tms_iff (t : Tree) : gfpdCodeB false t = true ↔ ∃ xs, t = gtTms xs :=
  ⟨(gfpd_code_sound t).2, by rintro ⟨xs, rfl⟩; exact gfpd_tms_complete xs⟩

theorem gfpd_srt_sound (t : Tree) (h : gfpdSrtB t = true) : ∃ A : Srt, t = gtSrt A := by
  cases t with
  | leaf => simp [gfpdSrtB] at h
  | stem u => simp [gfpdSrtB] at h
  | fork a b =>
    change (gfprIsNumB a && gfpdCodeB false b) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨xs, rfl⟩ := (gfpd_code_sound b).2 h.2
    obtain ⟨n, rfl⟩ := gfpr_isnumB_sound a h.1
    exact ⟨⟨n, xs⟩, rfl⟩

theorem gfpd_srt_complete (A : Srt) : gfpdSrtB (gtSrt A) = true := by
  obtain ⟨n, xs⟩ := A
  show (gfprIsNumB (Tree.num n) && gfpdCodeB false (gtTms xs)) = true
  rw [gfpr_isnumB_num, gfpd_tms_complete xs]
  try rfl

theorem gfpd_srt_iff (t : Tree) : gfpdSrtB t = true ↔ ∃ A : Srt, t = gtSrt A :=
  ⟨gfpd_srt_sound t, by rintro ⟨A, rfl⟩; exact gfpd_srt_complete A⟩

/-! ## Compiled entry trees: executed decisions on every raw tree -/

def gfpdNumT : Tree := Tree.fxEntry gfpdProg 0
def gfpdTmT : Tree := Tree.fxEntry gfpdProg 1
def gfpdTmsT : Tree := Tree.fxEntry gfpdProg 2
def gfpdSrtT : Tree := Tree.fxEntry gfpdProg 3

theorem gfpd_num_exec (t : Tree) : ∃ n, Tree.EvalC gfpdNumT t (gtBool (gfprIsNumB t)) n :=
  gnpEntry_exec gfpd_slot0 (gfpd_num_run t)

theorem gfpd_tm_exec (t : Tree) : ∃ n, Tree.EvalC gfpdTmT t (gtBool (gfpdCodeB true t)) n :=
  gnpEntry_exec gfpd_slot1 (gfpd_code_run t).1

theorem gfpd_tms_exec (t : Tree) : ∃ n, Tree.EvalC gfpdTmsT t (gtBool (gfpdCodeB false t)) n :=
  gnpEntry_exec gfpd_slot2 (gfpd_code_run t).2

theorem gfpd_srt_exec (t : Tree) : ∃ n, Tree.EvalC gfpdSrtT t (gtBool (gfpdSrtB t)) n :=
  gnpEntry_exec gfpd_slot3 (gfpd_srt_run t)

/-- Generic: an entry tree computing `gtBool (s t)` returns `tt` exactly
when `s t = true`. -/
theorem gfpd_decides {T t : Tree} {b : Bool} (hx : ∃ n, Tree.EvalC T t (gtBool b) n) :
    (∃ n, Tree.EvalC T t Tree.tt n) ↔ b = true := by
  obtain ⟨n0, h0⟩ := hx
  constructor
  · rintro ⟨n, hn⟩
    have he := (Tree.EvalC.det hn h0).1
    exact (gfp_gtBool_injective true b he).symm
  · intro hb
    rw [hb] at h0
    exact ⟨n0, h0⟩

theorem gfpd_tm_decides (t : Tree) : (∃ n, Tree.EvalC gfpdTmT t Tree.tt n) ↔ ∃ x, t = gtTm x :=
  (gfpd_decides (gfpd_tm_exec t)).trans (gfpd_tm_iff t)

theorem gfpd_tms_decides (t : Tree) : (∃ n, Tree.EvalC gfpdTmsT t Tree.tt n) ↔ ∃ xs, t = gtTms xs :=
  (gfpd_decides (gfpd_tms_exec t)).trans (gfpd_tms_iff t)

theorem gfpd_srt_decides (t : Tree) : (∃ n, Tree.EvalC gfpdSrtT t Tree.tt n) ↔ ∃ A : Srt, t = gtSrt A :=
  (gfpd_decides (gfpd_srt_exec t)).trans (gfpd_srt_iff t)

theorem gfpd_num_decides (t : Tree) : (∃ n, Tree.EvalC gfpdNumT t Tree.tt n) ↔ ∃ n, t = Tree.num n :=
  (gfpd_decides (gfpd_num_exec t)).trans (gfpd_num_iff t)

/-! ## Controls: malformed codec trees are rejected -/

theorem gfpd_controls (x : Tm) (u v : Tree) :
    gfpdCodeB true (.stem (.fork u v)) = false ∧
    gfpdCodeB true .leaf = false ∧
    gfpdCodeB true (.fork (.stem (.fork u v)) .leaf) = false ∧
    gfpdCodeB false (.stem u) = false ∧
    gfpdCodeB false (.fork (gtTm x) (.stem u)) = false ∧
    gfpdSrtB (.fork (.fork u v) .leaf) = false ∧
    gfpdSrtB (.stem u) = false := by
  refine ⟨gfpr_isnumB_spine 0 u v, rfl, ?_, rfl, ?_, rfl, rfl⟩
  · show (gfprIsNumB (.stem (.fork u v)) && gfpdCodeB false .leaf) = false
    rw [show gfprIsNumB (.stem (.fork u v)) = false from gfpr_isnumB_spine 1 u v]
    try rfl
  · show (gfpdCodeB true (gtTm x) && gfpdCodeB false (.stem u)) = false
    rw [show gfpdCodeB false (.stem u) = false from rfl]
    cases gfpdCodeB true (gtTm x) <;> rfl

end Gat
end TreeCalculus

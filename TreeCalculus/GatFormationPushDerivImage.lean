/-
# N5 lane 2: an executed `gtDeriv` image recognizer on every raw tree

The next obligation recommended by DerivCodec review R1. The FIXED program
`gfpdProg` (indices 0–4: numeral, term, term list, sort, AND) is extended by
APPENDED bodies `gfpeQ` at indices ≥ 5. Indices 0–4 are unchanged, and the
reuse of their runs is proved by an explicit append lift (`gfpe_lift`), not
assumed.

## The 21 rules

The recognizer follows the actual `gtDeriv` constructors in order. A rule is
encoded as `fork (num tag) payload`, and each tag has a payload kind:

| Tags | Kind | Payload |
|---|---|---|
| 0 (`teleNil`) | 0 | exactly `leaf` |
| 2, 3, 4, 6, 7, 10, 12, 13, 15, 17, 19 | 1 | `D` |
| 1, 18, 20 | 2 | `fork D D` |
| 5, 9, 14 | 3 | `fork (gtSrt A) (fork D D)` |
| 8 | 4 | `fork (gtTm u) (fork D D)` |
| 11, 16 | 5 | `fork (num k) (fork (gtTms σ) D)` |

## Program (all executed FO bodies)

- index 5, `gfpeDerivF`: a non-fork input yields `leaf`; `fork tg p` calls the
  tag chain at index 6.
- indices 6+k, k = 0..20, `gfpeTF k`: on `fork tg p`, a `leaf` tag runs the
  payload check for kind(k); a `stem tg'` tag calls index 6+(k+1) on
  `fork tg' p`; a `fork` tag yields `leaf`.
- index 27: `leaf` (a tag numeral above 20 is refused).
- Payload checks use only calls 0–3 (codec slots) and 5 (recursive
  derivations), combined by the executed AND at index 4. No step is
  short-circuited.

## Evidence (for EVERY tree `t`)

- `gfpe_deriv_run` / `gfpe_deriv_exec`: an actual FO run and an actual compiled
  `fxEntry` run return `gtBool b` with `b = true ↔ ∃ d, t = gtDeriv d`.
  Totality is proved by strong induction on tree size.
- `gfpe_deriv_decides`: a `tt` run exists iff `t` is a `gtDeriv` image.
- `gfpe_deriv_result`: ANY run has result `tt` (an image) or `leaf` (not
  one), by `EvalC.det`.
- `gfpe_isD_fork`: the exact decoding characterization. `fork tg p` is an
  image iff `tg = num j` with `j ≤ 20` and `p` satisfies kind(j) with
  recursive sub-images. This makes the 21-row table a THEOREM, through
  `gfpe_deriv_shape` and `gfpe_deriv_of_shape`.
- Executed refusal controls (`gfpe_controls`): tag 21; a non-`leaf` tag-0
  payload; a non-numeral tag; a malformed sort inside `conv`; a malformed
  term list inside `ax`; a non-derivation (`leaf`) sub-slot. One acceptance
  instance.

## Not claimed

- Codec SYNTAX only. Image membership is not scoping, typing, validity or
  authentication.
- No gate is wired. RawPeer's certificate slots are unchanged, so RP1 stays
  open until a separate gate layer exists. RP2 is unchanged.
- Counts are existential. EvalC only.

Imports only the compiled DerivCodec. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushDerivCodec

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Image predicates -/

abbrev gfpeIsD (t : Tree) : Prop := ∃ d : Deriv, t = gtDeriv d
abbrev gfpeIsNum (t : Tree) : Prop := ∃ n : Nat, t = Tree.num n
abbrev gfpeIsTm (t : Tree) : Prop := ∃ x : Tm, t = gtTm x
abbrev gfpeIsTms (t : Tree) : Prop := ∃ xs : List Tm, t = gtTms xs
abbrev gfpeIsSrt (t : Tree) : Prop := ∃ A : Srt, t = gtSrt A
abbrev gfpePairP (P1 P2 : Tree → Prop) (p : Tree) : Prop := ∃ s q, p = Tree.fork s q ∧ P1 s ∧ P2 q

/-- Tag → payload kind (the 21-row table; `6` = refused). -/
def gfpeKind : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 3 | 6 => 1 | 7 => 1 | 8 => 4 | 9 => 3
  | 10 => 1 | 11 => 5 | 12 => 1 | 13 => 1 | 14 => 3 | 15 => 1 | 16 => 5 | 17 => 1 | 18 => 2
  | 19 => 1 | 20 => 2 | _ => 6

def gfpeKindOK : Nat → Tree → Prop
  | 0 => fun p => p = Tree.leaf
  | 1 => gfpeIsD
  | 2 => gfpePairP gfpeIsD gfpeIsD
  | 3 => gfpePairP gfpeIsSrt (gfpePairP gfpeIsD gfpeIsD)
  | 4 => gfpePairP gfpeIsTm (gfpePairP gfpeIsD gfpeIsD)
  | 5 => gfpePairP gfpeIsNum (gfpePairP gfpeIsTms gfpeIsD)
  | _ => fun _ => False

theorem gfpe_isD_intro (d : Deriv) : gfpeIsD (gtDeriv d) := ⟨d, rfl⟩
theorem gfpe_num_intro (n : Nat) : gfpeIsNum (Tree.num n) := ⟨n, rfl⟩
theorem gfpe_tm_intro (x : Tm) : gfpeIsTm (gtTm x) := ⟨x, rfl⟩
theorem gfpe_tms_intro (xs : List Tm) : gfpeIsTms (gtTms xs) := ⟨xs, rfl⟩
theorem gfpe_srt_intro (A : Srt) : gfpeIsSrt (gtSrt A) := ⟨A, rfl⟩

theorem gfpe_pair_intro {P1 P2 : Tree → Prop} {s q : Tree} (h1 : P1 s) (h2 : P2 q) :
    gfpePairP P1 P2 (.fork s q) := ⟨s, q, rfl, h1, h2⟩

/-! ## The 21-row table as a theorem -/

theorem gfpe_deriv_shape : ∀ d : Deriv,
    ∃ j p, gtDeriv d = .fork (Tree.num j) p ∧ j ≤ 20 ∧ gfpeKindOK (gfpeKind j) p
  | .teleNil => ⟨0, .leaf, rfl, by omega, rfl⟩
  | .teleCons dA dΔ => ⟨1, _, rfl, by omega, gfpe_pair_intro (gfpe_isD_intro dA) (gfpe_isD_intro dΔ)⟩
  | .sortSym d => ⟨2, _, rfl, by omega, gfpe_isD_intro d⟩
  | .var d => ⟨3, _, rfl, by omega, gfpe_isD_intro d⟩
  | .op d => ⟨4, _, rfl, by omega, gfpe_isD_intro d⟩
  | .conv A dt dAB => ⟨5, _, rfl, by omega,
      gfpe_pair_intro (gfpe_srt_intro A) (gfpe_pair_intro (gfpe_isD_intro dt) (gfpe_isD_intro dAB))⟩
  | .refl d => ⟨6, _, rfl, by omega, gfpe_isD_intro d⟩
  | .symm d => ⟨7, _, rfl, by omega, gfpe_isD_intro d⟩
  | .trans u d1 d2 => ⟨8, _, rfl, by omega,
      gfpe_pair_intro (gfpe_tm_intro u) (gfpe_pair_intro (gfpe_isD_intro d1) (gfpe_isD_intro d2))⟩
  | .convEq A d dAB => ⟨9, _, rfl, by omega,
      gfpe_pair_intro (gfpe_srt_intro A) (gfpe_pair_intro (gfpe_isD_intro d) (gfpe_isD_intro dAB))⟩
  | .opCong d => ⟨10, _, rfl, by omega, gfpe_isD_intro d⟩
  | .ax k σ dσ => ⟨11, _, rfl, by omega,
      gfpe_pair_intro (gfpe_num_intro k) (gfpe_pair_intro (gfpe_tms_intro σ) (gfpe_isD_intro dσ))⟩
  | .sortRefl d => ⟨12, _, rfl, by omega, gfpe_isD_intro d⟩
  | .sortSymm d => ⟨13, _, rfl, by omega, gfpe_isD_intro d⟩
  | .sortTrans B d1 d2 => ⟨14, _, rfl, by omega,
      gfpe_pair_intro (gfpe_srt_intro B) (gfpe_pair_intro (gfpe_isD_intro d1) (gfpe_isD_intro d2))⟩
  | .sortCong d => ⟨15, _, rfl, by omega, gfpe_isD_intro d⟩
  | .sortAx k σ dσ => ⟨16, _, rfl, by omega,
      gfpe_pair_intro (gfpe_num_intro k) (gfpe_pair_intro (gfpe_tms_intro σ) (gfpe_isD_intro dσ))⟩
  | .argsNil dΓ => ⟨17, _, rfl, by omega, gfpe_isD_intro dΓ⟩
  | .argsCons d ds => ⟨18, _, rfl, by omega, gfpe_pair_intro (gfpe_isD_intro d) (gfpe_isD_intro ds)⟩
  | .argsEqNil dΓ => ⟨19, _, rfl, by omega, gfpe_isD_intro dΓ⟩
  | .argsEqCons d ds => ⟨20, _, rfl, by omega, gfpe_pair_intro (gfpe_isD_intro d) (gfpe_isD_intro ds)⟩

theorem gfpe_deriv_of_shape (j : Nat) (hj : j ≤ 20) (p : Tree) (h : gfpeKindOK (gfpeKind j) p) :
    gfpeIsD (.fork (Tree.num j) p) := by
  match j, hj, h with
  | 0, _, h =>
    have h' : p = Tree.leaf := h
    subst h'
    exact ⟨.teleNil, rfl⟩
  | 1, _, h =>
    obtain ⟨x, y, rfl, ⟨d1, rfl⟩, ⟨d2, rfl⟩⟩ := (h : gfpePairP gfpeIsD gfpeIsD p)
    exact ⟨.teleCons d1 d2, rfl⟩
  | 2, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.sortSym d, rfl⟩
  | 3, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.var d, rfl⟩
  | 4, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.op d, rfl⟩
  | 5, _, h =>
    obtain ⟨s, q, rfl, ⟨A, rfl⟩, ⟨x, y, rfl, ⟨d1, rfl⟩, ⟨d2, rfl⟩⟩⟩ :=
      (h : gfpePairP gfpeIsSrt (gfpePairP gfpeIsD gfpeIsD) p)
    exact ⟨.conv A d1 d2, rfl⟩
  | 6, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.refl d, rfl⟩
  | 7, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.symm d, rfl⟩
  | 8, _, h =>
    obtain ⟨s, q, rfl, ⟨u, rfl⟩, ⟨x, y, rfl, ⟨d1, rfl⟩, ⟨d2, rfl⟩⟩⟩ :=
      (h : gfpePairP gfpeIsTm (gfpePairP gfpeIsD gfpeIsD) p)
    exact ⟨.trans u d1 d2, rfl⟩
  | 9, _, h =>
    obtain ⟨s, q, rfl, ⟨A, rfl⟩, ⟨x, y, rfl, ⟨d1, rfl⟩, ⟨d2, rfl⟩⟩⟩ :=
      (h : gfpePairP gfpeIsSrt (gfpePairP gfpeIsD gfpeIsD) p)
    exact ⟨.convEq A d1 d2, rfl⟩
  | 10, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.opCong d, rfl⟩
  | 11, _, h =>
    obtain ⟨n, q, rfl, ⟨k, rfl⟩, ⟨ts, x, rfl, ⟨σ, rfl⟩, ⟨d, rfl⟩⟩⟩ :=
      (h : gfpePairP gfpeIsNum (gfpePairP gfpeIsTms gfpeIsD) p)
    exact ⟨.ax k σ d, rfl⟩
  | 12, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.sortRefl d, rfl⟩
  | 13, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.sortSymm d, rfl⟩
  | 14, _, h =>
    obtain ⟨s, q, rfl, ⟨A, rfl⟩, ⟨x, y, rfl, ⟨d1, rfl⟩, ⟨d2, rfl⟩⟩⟩ :=
      (h : gfpePairP gfpeIsSrt (gfpePairP gfpeIsD gfpeIsD) p)
    exact ⟨.sortTrans A d1 d2, rfl⟩
  | 15, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.sortCong d, rfl⟩
  | 16, _, h =>
    obtain ⟨n, q, rfl, ⟨k, rfl⟩, ⟨ts, x, rfl, ⟨σ, rfl⟩, ⟨d, rfl⟩⟩⟩ :=
      (h : gfpePairP gfpeIsNum (gfpePairP gfpeIsTms gfpeIsD) p)
    exact ⟨.sortAx k σ d, rfl⟩
  | 17, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.argsNil d, rfl⟩
  | 18, _, h =>
    obtain ⟨x, y, rfl, ⟨d1, rfl⟩, ⟨d2, rfl⟩⟩ := (h : gfpePairP gfpeIsD gfpeIsD p)
    exact ⟨.argsCons d1 d2, rfl⟩
  | 19, _, h =>
    obtain ⟨d, rfl⟩ := (h : gfpeIsD p)
    exact ⟨.argsEqNil d, rfl⟩
  | 20, _, h =>
    obtain ⟨x, y, rfl, ⟨d1, rfl⟩, ⟨d2, rfl⟩⟩ := (h : gfpePairP gfpeIsD gfpeIsD p)
    exact ⟨.argsEqCons d1 d2, rfl⟩
  | n + 21, hj, _ => exact absurd hj (by omega)

/-- Exact decoding characterization of a fork. -/
theorem gfpe_isD_fork (tg p : Tree) :
    gfpeIsD (.fork tg p) ↔ ∃ j, tg = Tree.num j ∧ j ≤ 20 ∧ gfpeKindOK (gfpeKind j) p := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨j, p', he, hj, hk⟩ := gfpe_deriv_shape d
    rw [he] at hd
    injection hd with e1 e2
    subst e2
    exact ⟨j, e1, hj, hk⟩
  · rintro ⟨j, rfl, hj, hk⟩
    exact gfpe_deriv_of_shape j hj p hk

theorem gfpe_not_isD_leaf : ¬ gfpeIsD Tree.leaf := by
  rintro ⟨d, hd⟩
  obtain ⟨j, p, he, _⟩ := gfpe_deriv_shape d
  rw [he] at hd
  cases hd

theorem gfpe_not_isD_stem (u : Tree) : ¬ gfpeIsD (.stem u) := by
  rintro ⟨d, hd⟩
  obtain ⟨j, p, he, _⟩ := gfpe_deriv_shape d
  rw [he] at hd
  cases hd

/-! ## The appended program -/

def gfpeK0 : Tree.FO := .case (.var 0) gfpdTT .leaf .leaf

def gfpeK1 : Tree.FO := .call 5 (.var 0)

/-- On `fork s q`: codec/derivation `c` on `s`, AND `R` evaluated with `q` at
index 0. Non-forks give `leaf`. -/
def gfpePre (c : Nat) (R : Tree.FO) : Tree.FO := .case (.var 0) .leaf .leaf (gfpdAnd (.call c (.var 1)) R)

def gfpeShapeF : Nat → Tree.FO
  | 0 => gfpeK0
  | 1 => gfpeK1
  | 2 => gfpePre 5 gfpeK1
  | 3 => gfpePre 3 (gfpePre 5 gfpeK1)
  | 4 => gfpePre 1 (gfpePre 5 gfpeK1)
  | 5 => gfpePre 0 (gfpePre 2 gfpeK1)
  | _ => .leaf

def gfpeTF (k : Nat) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (gfpeShapeF (gfpeKind k)) (.call (6 + (k + 1)) (.fork (.var 0) (.var 1))) .leaf)

def gfpeDerivF : Tree.FO := .case (.var 0) .leaf .leaf (.call 6 (.var 2))

def gfpeQ : List Tree.FO :=
  [gfpeDerivF, gfpeTF 0, gfpeTF 1, gfpeTF 2, gfpeTF 3, gfpeTF 4, gfpeTF 5, gfpeTF 6, gfpeTF 7,
    gfpeTF 8, gfpeTF 9, gfpeTF 10, gfpeTF 11, gfpeTF 12, gfpeTF 13, gfpeTF 14, gfpeTF 15,
    gfpeTF 16, gfpeTF 17, gfpeTF 18, gfpeTF 19, gfpeTF 20, .leaf]

def gfpeP : List Tree.FO := gfpdProg ++ gfpeQ

theorem gfpeP_slot4 : gfpeP[4]? = some gfpdAndF := rfl
theorem gfpeP_slot5 : gfpeP[5]? = some gfpeDerivF := rfl
theorem gfpeP_slot6 : gfpeP[6]? = some (gfpeTF 0) := rfl
theorem gfpeP_slotR : gfpeP[6 + (20 + 1)]? = some Tree.FO.leaf := rfl

theorem gfpeP_slotT (k : Nat) (hk : k ≤ 20) : gfpeP[6 + k]? = some (gfpeTF k) := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | n + 21, h => exact absurd h (by omega)

/-- Append lift: every run of the fixed program is a run of the extension. -/
theorem gfpe_lift (Q : List Tree.FO) {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gfpdProg env e r) : Tree.Run (gfpdProg ++ Q) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.Run.call ia _ ib
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem gfpe_and_run {env : List Tree} {a b : Tree.FO} {x y : Bool}
    (ha : Tree.Run gfpeP env a (gtBool x)) (hb : Tree.Run gfpeP env b (gtBool y)) :
    Tree.Run gfpeP env (gfpdAnd a b) (gtBool (x && y)) := by
  apply Tree.Run.call (Tree.Run.fork ha hb) gfpeP_slot4
  cases x
  · exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf)
  · exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.var rfl))

/-! ## Run facts, relative to a size bound -/

def gfpeSize : Tree → Nat
  | .leaf => 1
  | .stem u => gfpeSize u + 1
  | .fork a b => gfpeSize a + gfpeSize b + 1

theorem gfpe_size_pos (t : Tree) : 0 < gfpeSize t := by
  cases t <;> simp only [gfpeSize] <;> omega

abbrev gfpeDerivRun (s : Tree) : Prop :=
  ∃ b, Tree.Run gfpeP [s] gfpeDerivF (gtBool b) ∧ (b = true ↔ gfpeIsD s)

/-- A body run on `q :: rest`, deciding `pred q`. -/
abbrev gfpeRF (R : Tree.FO) (pred : Tree → Prop) (N : Nat) : Prop :=
  ∀ (q : Tree) (rest : List Tree), gfpeSize q ≤ N →
    ∃ b, Tree.Run gfpeP (q :: rest) R (gtBool b) ∧ (b = true ↔ pred q)

/-- A called body (index `c`), deciding `pred`. -/
abbrev gfpeCF (c : Nat) (pred : Tree → Prop) (N : Nat) : Prop :=
  ∃ body, gfpeP[c]? = some body ∧
    ∀ s, gfpeSize s ≤ N → ∃ b, Tree.Run gfpeP [s] body (gtBool b) ∧ (b = true ↔ pred s)

theorem gfpe_num_cf (N : Nat) : gfpeCF 0 gfpeIsNum N :=
  ⟨gfpdNumF, rfl, fun s _ => ⟨_, gfpe_lift gfpeQ (gfpd_num_run s), gfpd_num_iff s⟩⟩

theorem gfpe_tm_cf (N : Nat) : gfpeCF 1 gfpeIsTm N :=
  ⟨gfpdTmF, rfl, fun s _ => ⟨_, gfpe_lift gfpeQ (gfpd_code_run s).1, gfpd_tm_iff s⟩⟩

theorem gfpe_tms_cf (N : Nat) : gfpeCF 2 gfpeIsTms N :=
  ⟨gfpdTmsF, rfl, fun s _ => ⟨_, gfpe_lift gfpeQ (gfpd_code_run s).2, gfpd_tms_iff s⟩⟩

theorem gfpe_srt_cf (N : Nat) : gfpeCF 3 gfpeIsSrt N :=
  ⟨gfpdSrtF, rfl, fun s _ => ⟨_, gfpe_lift gfpeQ (gfpd_srt_run s), gfpd_srt_iff s⟩⟩

theorem gfpe_k0_rf (N : Nat) : gfpeRF gfpeK0 (fun p => p = Tree.leaf) N := by
  intro q rest _
  cases q with
  | leaf => exact ⟨true, Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.stem Tree.Run.leaf), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | stem u =>
    exact ⟨false, Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf,
      ⟨fun h => absurd h (by decide), fun h => by cases h⟩⟩
  | fork a b =>
    exact ⟨false, Tree.Run.caseFork (Tree.Run.var rfl) Tree.Run.leaf,
      ⟨fun h => absurd h (by decide), fun h => by cases h⟩⟩

theorem gfpe_k1_rf {N : Nat} (hD : ∀ s, gfpeSize s ≤ N → gfpeDerivRun s) : gfpeRF gfpeK1 gfpeIsD N := by
  intro q rest hq
  obtain ⟨b, hb, hi⟩ := hD q hq
  exact ⟨b, Tree.Run.call (Tree.Run.var rfl) gfpeP_slot5 hb, hi⟩

theorem gfpe_rej_rf (N : Nat) : gfpeRF Tree.FO.leaf (fun _ => False) N := by
  intro q rest _
  exact ⟨false, Tree.Run.leaf, ⟨fun h => absurd h (by decide), fun h => h.elim⟩⟩

theorem gfpe_pre_rf {c : Nat} {R : Tree.FO} {pc pr : Tree → Prop} {N : Nat}
    (hc : gfpeCF c pc N) (hr : gfpeRF R pr N) : gfpeRF (gfpePre c R) (gfpePairP pc pr) N := by
  obtain ⟨body, hslot, hbody⟩ := hc
  intro p rest hp
  cases p with
  | leaf =>
    refine ⟨false, Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf, ⟨fun h => absurd h (by decide), ?_⟩⟩
    intro h
    obtain ⟨_, _, he, _, _⟩ := h
    cases he
  | stem u =>
    refine ⟨false, Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf, ⟨fun h => absurd h (by decide), ?_⟩⟩
    intro h
    obtain ⟨_, _, he, _, _⟩ := h
    cases he
  | fork s q =>
    have hp' : gfpeSize s + gfpeSize q + 1 ≤ N := hp
    obtain ⟨bs, hs, hsi⟩ := hbody s (by omega)
    obtain ⟨bq, hq, hqi⟩ := hr q (s :: .fork s q :: rest) (by omega)
    refine ⟨bs && bq,
      Tree.Run.caseFork (Tree.Run.var rfl) (gfpe_and_run (Tree.Run.call (Tree.Run.var rfl) hslot hs) hq), ?_⟩
    rw [Bool.and_eq_true, hsi, hqi]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨s, q, rfl, h1, h2⟩
    · rintro ⟨s', q', he, h1, h2⟩
      injection he with e1 e2
      subst e1
      subst e2
      exact ⟨h1, h2⟩

theorem gfpe_shape_rf (c : Nat) {N : Nat} (hD : ∀ s, gfpeSize s ≤ N → gfpeDerivRun s) :
    gfpeRF (gfpeShapeF c) (gfpeKindOK c) N :=
  match c with
  | 0 => gfpe_k0_rf N
  | 1 => gfpe_k1_rf hD
  | 2 => gfpe_pre_rf ⟨gfpeDerivF, gfpeP_slot5, hD⟩ (gfpe_k1_rf hD)
  | 3 => gfpe_pre_rf (gfpe_srt_cf N) (gfpe_pre_rf ⟨gfpeDerivF, gfpeP_slot5, hD⟩ (gfpe_k1_rf hD))
  | 4 => gfpe_pre_rf (gfpe_tm_cf N) (gfpe_pre_rf ⟨gfpeDerivF, gfpeP_slot5, hD⟩ (gfpe_k1_rf hD))
  | 5 => gfpe_pre_rf (gfpe_num_cf N) (gfpe_pre_rf (gfpe_tms_cf N) (gfpe_k1_rf hD))
  | _ + 6 => gfpe_rej_rf N

/-- The tag chain: from index `6+k`, the tag must be `num j` with `k+j ≤ 20`
and the payload must satisfy kind(k+j). -/
theorem gfpe_chain {N : Nat} (hD : ∀ s, gfpeSize s ≤ N → gfpeDerivRun s) (p : Tree) (hp : gfpeSize p ≤ N) :
    ∀ (tg : Tree) (k : Nat), k ≤ 20 →
      ∃ b, Tree.Run gfpeP [.fork tg p] (gfpeTF k) (gtBool b) ∧
        (b = true ↔ ∃ j, tg = Tree.num j ∧ k + j ≤ 20 ∧ gfpeKindOK (gfpeKind (k + j)) p) := by
  intro tg
  induction tg with
  | leaf =>
    intro k _
    obtain ⟨b, hb, hi⟩ := gfpe_shape_rf (gfpeKind k) hD p [.leaf, .fork .leaf p] hp
    refine ⟨b, Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl) hb), ?_⟩
    rw [hi]
    constructor
    · intro h
      exact ⟨0, rfl, by omega, h⟩
    · rintro ⟨j, hj, _, h⟩
      cases j with
      | zero => exact h
      | succ j =>
        exact absurd hj (fun e => by
          change Tree.leaf = Tree.stem (Tree.num j) at e
          cases e)
  | stem tg' ih =>
    intro k hk
    rcases Nat.lt_or_ge k 20 with hlt | hge
    · obtain ⟨b, hb, hi⟩ := ih (k + 1) (by omega)
      refine ⟨b, Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl)
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) (gfpeP_slotT (k + 1) (by omega)) hb)), ?_⟩
      rw [hi]
      constructor
      · rintro ⟨j, rfl, h1, h2⟩
        refine ⟨j + 1, rfl, by omega, ?_⟩
        rw [show k + (j + 1) = k + 1 + j by omega]
        exact h2
      · rintro ⟨j, hj, h1, h2⟩
        cases j with
        | zero =>
          exact absurd hj (fun e => by
            change Tree.stem tg' = Tree.leaf at e
            cases e)
        | succ j =>
          have e : tg' = Tree.num j := by
            change Tree.stem tg' = Tree.stem (Tree.num j) at hj
            exact Tree.stem.inj hj
          refine ⟨j, e, by omega, ?_⟩
          rw [show k + 1 + j = k + (j + 1) by omega]
          exact h2
    · have hk20 : k = 20 := by omega
      subst hk20
      refine ⟨false, Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl)
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) gfpeP_slotR Tree.Run.leaf)), ?_⟩
      constructor
      · intro h
        exact absurd h (by decide)
      · rintro ⟨j, hj, h1, _⟩
        cases j with
        | zero =>
          exact absurd hj (fun e => by
            change Tree.stem tg' = Tree.leaf at e
            cases e)
        | succ j => exact absurd h1 (by omega)
  | fork a b _ _ =>
    intro k _
    refine ⟨false, Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseFork (Tree.Run.var rfl) Tree.Run.leaf), ?_⟩
    constructor
    · intro h
      exact absurd h (by decide)
    · rintro ⟨j, hj, _, _⟩
      exact absurd hj.symm (gfpg_num_ne_fork j a b)

theorem gfpe_deriv_aux (N : Nat) : ∀ t, gfpeSize t ≤ N → gfpeDerivRun t := by
  induction N with
  | zero =>
    intro t h
    exact absurd h (by have := gfpe_size_pos t; omega)
  | succ N ih =>
    intro t ht
    cases t with
    | leaf =>
      exact ⟨false, Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf,
        ⟨fun h => absurd h (by decide), fun h => absurd h gfpe_not_isD_leaf⟩⟩
    | stem u =>
      exact ⟨false, Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf,
        ⟨fun h => absurd h (by decide), fun h => absurd h (gfpe_not_isD_stem u)⟩⟩
    | fork tg p =>
      have hp : gfpeSize p ≤ N := by
        have h' : gfpeSize tg + gfpeSize p + 1 ≤ N + 1 := ht
        omega
      obtain ⟨b, hb, hi⟩ := gfpe_chain ih p hp tg 0 (by omega)
      refine ⟨b, Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.call (Tree.Run.var rfl) gfpeP_slot6 hb), ?_⟩
      rw [hi, gfpe_isD_fork]
      simp only [Nat.zero_add]

/-! ## Total execution, decision and determinism on every tree -/

theorem gfpe_deriv_run (t : Tree) :
    ∃ b, Tree.Run gfpeP [t] gfpeDerivF (gtBool b) ∧ (b = true ↔ ∃ d, t = gtDeriv d) :=
  gfpe_deriv_aux (gfpeSize t) t (Nat.le_refl _)

def gfpeDerivT : Tree := Tree.fxEntry gfpeP 5

theorem gfpe_deriv_exec (t : Tree) :
    ∃ b, (∃ n, Tree.EvalC gfpeDerivT t (gtBool b) n) ∧ (b = true ↔ ∃ d, t = gtDeriv d) := by
  obtain ⟨b, hb, hi⟩ := gfpe_deriv_run t
  exact ⟨b, gnpEntry_exec gfpeP_slot5 hb, hi⟩

theorem gfpe_deriv_decides (t : Tree) :
    (∃ n, Tree.EvalC gfpeDerivT t Tree.tt n) ↔ ∃ d, t = gtDeriv d := by
  obtain ⟨b, hx, hi⟩ := gfpe_deriv_exec t
  exact (gfpd_decides hx).trans hi

/-- ANY run's result is `tt` exactly on images and `leaf` otherwise. -/
theorem gfpe_deriv_result {t r : Tree} {n : Nat} (h : Tree.EvalC gfpeDerivT t r n) :
    (r = Tree.tt ∧ ∃ d, t = gtDeriv d) ∨ (r = Tree.leaf ∧ ¬ ∃ d, t = gtDeriv d) := by
  obtain ⟨b, ⟨m, hm⟩, hi⟩ := gfpe_deriv_exec t
  have he := (Tree.EvalC.det h hm).1
  cases b with
  | false => exact Or.inr ⟨he, fun hd => absurd (hi.2 hd) (by decide)⟩
  | true => exact Or.inl ⟨he, hi.1 rfl⟩

theorem gfpe_deriv_accepts (d : Deriv) : ∃ n, Tree.EvalC gfpeDerivT (gtDeriv d) Tree.tt n :=
  (gfpe_deriv_decides _).2 ⟨d, rfl⟩

theorem gfpe_deriv_refuses (t : Tree) (h : ¬ ∃ d, t = gtDeriv d) :
    ∃ n, Tree.EvalC gfpeDerivT t Tree.leaf n := by
  obtain ⟨b, ⟨m, hm⟩, hi⟩ := gfpe_deriv_exec t
  cases b with
  | false => exact ⟨m, hm⟩
  | true => exact absurd (hi.1 rfl) h

/-! ## Executed refusal controls -/

theorem gfpe_bad_tag21 : ¬ ∃ d, (Tree.fork (Tree.num 21) Tree.leaf) = gtDeriv d := by
  intro h
  obtain ⟨j, hj, hle, _⟩ := (gfpe_isD_fork _ _).1 h
  have := gt_num_eq.1 hj
  omega

theorem gfpe_bad_tag0_payload : ¬ ∃ d, (Tree.fork (Tree.num 0) (.stem .leaf)) = gtDeriv d := by
  intro h
  obtain ⟨j, hj, _, hk⟩ := (gfpe_isD_fork _ _).1 h
  have e := gt_num_eq.1 hj
  subst e
  have h2 : (Tree.stem Tree.leaf : Tree) = Tree.leaf := hk
  cases h2

theorem gfpe_bad_tag_fork : ¬ ∃ d, (Tree.fork (.fork .leaf .leaf) .leaf) = gtDeriv d := by
  intro h
  obtain ⟨j, hj, _, _⟩ := (gfpe_isD_fork _ _).1 h
  exact gfpg_num_ne_fork j .leaf .leaf hj.symm

/-- `conv` (tag 5) whose sort slot has a non-numeral symbol. -/
theorem gfpe_bad_nested_sort (x y : Tree) :
    ¬ ∃ d, (Tree.fork (Tree.num 5) (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork x y))) = gtDeriv d := by
  intro h
  obtain ⟨j, hj, _, hk⟩ := (gfpe_isD_fork _ _).1 h
  have e := gt_num_eq.1 hj
  subst e
  obtain ⟨s, q, he, ⟨A, hA⟩, _⟩ := (hk : gfpePairP gfpeIsSrt (gfpePairP gfpeIsD gfpeIsD) _)
  injection he with e1 _
  subst e1
  have h3 : Tree.fork (Tree.fork .leaf .leaf) .leaf = Tree.fork (Tree.num A.sym) (gtTms A.args) := hA
  injection h3 with h4 _
  exact gfpg_num_ne_fork _ _ _ h4.symm

/-- `ax` (tag 11) whose substitution slot is not a term list. -/
theorem gfpe_bad_nested_tms (y : Tree) :
    ¬ ∃ d, (Tree.fork (Tree.num 11) (.fork (Tree.num 0) (.fork (.stem .leaf) y))) = gtDeriv d := by
  intro h
  obtain ⟨j, hj, _, hk⟩ := (gfpe_isD_fork _ _).1 h
  have e := gt_num_eq.1 hj
  subst e
  obtain ⟨n, q, he, _, ⟨ts, x, hq, ⟨σ, hσ⟩, _⟩⟩ :=
    (hk : gfpePairP gfpeIsNum (gfpePairP gfpeIsTms gfpeIsD) _)
  injection he with _ e2
  subst e2
  injection hq with e3 _
  subst e3
  have hc := (gfpd_tms_iff _).2 ⟨σ, hσ⟩
  exact absurd hc (by decide)

/-- `sortSym` (tag 2) whose derivation slot is `leaf`. -/
theorem gfpe_bad_nested_deriv : ¬ ∃ d, (Tree.fork (Tree.num 2) .leaf) = gtDeriv d := by
  intro h
  obtain ⟨j, hj, _, hk⟩ := (gfpe_isD_fork _ _).1 h
  have e := gt_num_eq.1 hj
  subst e
  exact gfpe_not_isD_leaf hk

/-- Each malformed tree has an actual run of the compiled recognizer to `leaf`;
one well-formed derivation is accepted. -/
theorem gfpe_controls (x y : Tree) :
    (∃ n, Tree.EvalC gfpeDerivT (.fork (Tree.num 21) .leaf) .leaf n) ∧
    (∃ n, Tree.EvalC gfpeDerivT (.fork (Tree.num 0) (.stem .leaf)) .leaf n) ∧
    (∃ n, Tree.EvalC gfpeDerivT (.fork (.fork .leaf .leaf) .leaf) .leaf n) ∧
    (∃ n, Tree.EvalC gfpeDerivT
      (.fork (Tree.num 5) (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork x y))) .leaf n) ∧
    (∃ n, Tree.EvalC gfpeDerivT (.fork (Tree.num 11) (.fork (Tree.num 0) (.fork (.stem .leaf) y))) .leaf n) ∧
    (∃ n, Tree.EvalC gfpeDerivT (.fork (Tree.num 2) .leaf) .leaf n) ∧
    (∃ n, Tree.EvalC gfpeDerivT (gtDeriv (.conv ⟨0, []⟩ .teleNil .teleNil)) Tree.tt n) :=
  ⟨gfpe_deriv_refuses _ gfpe_bad_tag21, gfpe_deriv_refuses _ gfpe_bad_tag0_payload,
    gfpe_deriv_refuses _ gfpe_bad_tag_fork, gfpe_deriv_refuses _ (gfpe_bad_nested_sort x y),
    gfpe_deriv_refuses _ (gfpe_bad_nested_tms y), gfpe_deriv_refuses _ gfpe_bad_nested_deriv,
    gfpe_deriv_accepts _⟩

end Gat
end TreeCalculus

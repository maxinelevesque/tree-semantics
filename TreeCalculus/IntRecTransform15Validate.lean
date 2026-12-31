/-
# Exact arbitrary-tree recognition before the reviewed transformer

`r15CodeValidateT` is a total tree program for precisely the existing closed
arithmetic encoding. It checks constructor shape, exact finite tags, nullary
operator payloads and arbitrary unary numerals. `r15CodeChecked` calls the
SAME reviewed transformer only after success and returns leaf on rejection.
Counted recognition derives a linear bound in literal input-tree size.

Not proved here. This recognizes the closed grammar, not arbitrary open
typed source. Semantic rule counts do not establish heap allocation or peak
storage, and malformed-input rejection does not fund a controller policy.
-/
import TreeCalculus.IntRecTransform15Cost

namespace TreeCalculus
open Tree Expr

def r15CodeBit (b : Bool) : Tree := if b then tt else ff

def r15CodeIsNum : Tree → Bool
  | .leaf => true
  | .stem t => r15CodeIsNum t
  | .fork _ _ => false

theorem r15CodeIsNum_num (n : Nat) : r15CodeIsNum (num n) = true := by
  induction n <;> simp_all [num, r15CodeIsNum]

theorem r15CodeIsNum_spec (t : Tree) : r15CodeIsNum t = true ↔ ∃ n, t = num n := by
  induction t with
  | leaf => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  | stem t ih =>
    constructor
    · intro h
      obtain ⟨n, hn⟩ := ih.mp h
      exact ⟨n+1, congrArg Tree.stem hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => cases hn
      | succ n =>
        exact ih.mpr ⟨n, Tree.stem.inj hn⟩
  | fork a b =>
    constructor
    · intro h; cases h
    · rintro ⟨n, hn⟩; cases n <;> cases hn

def r15CodeOpFlag : Tree → Bool
  | .fork tag tail =>
    if tag = num 15 then decide (tail = .leaf)
    else if tag = num 16 then decide (tail = .leaf) else false
  | _ => false

theorem r15CodeOpFlag_spec (t : Tree) : r15CodeOpFlag t = true ↔
    t = irs14TmCode .succ ∨ t = irs14TmCode .pred := by
  cases t with
  | leaf => simp [r15CodeOpFlag, irs14TmCode]
  | stem t => simp [r15CodeOpFlag, irs14TmCode]
  | fork tag tail =>
    by_cases h15 : tag = num 15 <;> by_cases h16 : tag = num 16 <;>
      simp_all [r15CodeOpFlag, irs14TmCode, Tree.fork.injEq, irs14Num_eq]

def r15CodeRecognize : Tree → Bool
  | .fork tag payload =>
    if tag = num 14 then r15CodeIsNum payload
    else if tag = num 3 then
      match payload with
      | .fork op a => if r15CodeOpFlag op then r15CodeRecognize a else false
      | _ => false
    else false
  | _ => false

theorem r15CodeRecognize_complete (e : r15CodeNat) :
    r15CodeRecognize (irs14TmCode (r15CodeSource e)) = true := by
  induction e with
  | lit n =>
    cases n <;> simp [r15CodeSource, irs14TmCode, num, r15CodeRecognize,
      r15CodeIsNum, r15CodeIsNum_num]
  | succ e ih =>
    simpa [r15CodeSource, irs14TmCode, r15CodeRecognize, r15CodeOpFlag, irs14Num_eq] using ih
  | pred e ih =>
    simpa [r15CodeSource, irs14TmCode, r15CodeRecognize, r15CodeOpFlag, irs14Num_eq] using ih

theorem r15CodeRecognize_sound (t : Tree) (h : r15CodeRecognize t = true) :
    ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) := by
  have child_lt (tag op a : Tree) : a.size < (Tree.fork tag (Tree.fork op a)).size := by
    simp only [Tree.size]
    omega
  have key : ∀ N (u : Tree), u.size ≤ N → r15CodeRecognize u = true →
      ∃ e : r15CodeNat, u = irs14TmCode (r15CodeSource e) := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro u hsize hu
      cases u with
      | leaf => cases hu
      | stem u => cases hu
      | fork tag payload =>
        cases payload with
        | leaf =>
          have h14 : tag = num 14 := by
            by_cases ht : tag = num 14
            · exact ht
            · simp [r15CodeRecognize, ht] at hu
          subst tag
          exact ⟨.lit 0, rfl⟩
        | stem p =>
          by_cases h14 : tag = num 14
          · have hn : r15CodeIsNum (.stem p) = true := by
              simpa [r15CodeRecognize, h14] using hu
            obtain ⟨n, hn⟩ := (r15CodeIsNum_spec (.stem p)).mp hn
            exact ⟨.lit n, by simp only [r15CodeSource, irs14TmCode, h14, hn]⟩
          · simp [r15CodeRecognize, h14] at hu
        | fork op a =>
          have hs : tag = num 3 ∧ r15CodeOpFlag op = true ∧ r15CodeRecognize a = true := by
            by_cases h14 : tag = num 14 <;> by_cases h3 : tag = num 3 <;>
              cases hop : r15CodeOpFlag op <;>
              simp_all [r15CodeRecognize, r15CodeIsNum]
          have hchild : a.size < N := Nat.lt_of_lt_of_le (child_lt tag op a) hsize
          obtain ⟨e, he⟩ := ih a.size hchild a (Nat.le_refl _) hs.2.2
          have ho := (r15CodeOpFlag_spec op).mp hs.2.1
          rcases ho with ho | ho
          · exact ⟨.succ e, by simp only [r15CodeSource, irs14TmCode, hs.1, ho, ← he]⟩
          · exact ⟨.pred e, by simp only [r15CodeSource, irs14TmCode, hs.1, ho, ← he]⟩
  exact key t.size t (Nat.le_refl _) h

theorem r15CodeRecognize_spec (t : Tree) : r15CodeRecognize t = true ↔
    ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) := by
  constructor
  · exact r15CodeRecognize_sound t
  · rintro ⟨e, rfl⟩
    exact r15CodeRecognize_complete e

/-- Rejecting closures, with one or two arguments; these do not inspect input. -/
def r15CodeNo : Tree := .fork .leaf ff
def r15CodeNo2 : Tree := .fork .leaf r15CodeNo

/-- Exact finite numeral test. The final leaf is checked as well as all stems. -/
def r15CodeExactT : Nat → Tree
  | 0 => .fork (.fork tt r15CodeNo) r15CodeNo2
  | k+1 => .fork (.fork ff (r15CodeExactT k)) r15CodeNo2

theorem r15CodeTStemC {w p q u y : Tree} {B : Nat} (h : r15CodeCounted p u y B) :
    r15CodeCounted (.fork (.fork w p) q) (.stem u) y (B+1) := by
  obtain ⟨n, hn, hB⟩ := h
  exact ⟨n+1, .tstem hn, by omega⟩

theorem r15CodeTForkC {w p q u v z y : Tree} {A B : Nat}
    (h1 : r15CodeCounted q u z A) (h2 : r15CodeCounted z v y B) :
    r15CodeCounted (.fork (.fork w p) q) (.fork u v) y (A+B+1) := by
  obtain ⟨a, ha, hA⟩ := h1
  obtain ⟨b, hb, hB⟩ := h2
  exact ⟨_, .tfork ha hb, by omega⟩

theorem r15CodeExactC (k : Nat) (t : Tree) :
    r15CodeCounted (r15CodeExactT k) t (r15CodeBit (decide (t = num k))) (k+3) := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf => exact ⟨1, .tleaf _ _ _, by omega⟩
    | stem t => exact ⟨2, .tstem (.k _ _), by omega⟩
    | fork a b => exact ⟨3, .tfork (.k _ _) (.k _ _), by omega⟩
  | succ k ih =>
    cases t with
    | leaf => exact ⟨1, .tleaf _ _ _, by omega⟩
    | stem t =>
      simpa [r15CodeExactT, num, r15CodeBit, Nat.add_assoc] using
        r15CodeTStemC (w := ff) (q := r15CodeNo2) (ih t)
    | fork a b => exact ⟨3, .tfork (.k _ _) (.k _ _), by omega⟩

theorem r15CodeExactYesC (k : Nat) : r15CodeCounted (r15CodeExactT k) (num k) tt (k+3) := by
  simpa [r15CodeBit] using r15CodeExactC k (num k)

theorem r15CodeExactNoC (k : Nat) (t : Tree) (h : t ≠ num k) :
    r15CodeCounted (r15CodeExactT k) t ff (k+3) := by
  simpa [r15CodeBit, h] using r15CodeExactC k t

def r15CodeNumBody : Expr (Option (Option Empty)) :=
  .app (tri (.const tt) (.var (some none)) (.const r15CodeNo2)) (.var none)
def r15CodeNumF : Tree := lam ρ0 (abs r15CodeNumBody)
def r15CodeNumT : Tree := fixOf r15CodeNumF

theorem r15CodeNumC (t : Tree) :
    r15CodeCounted r15CodeNumT t (r15CodeBit (r15CodeIsNum t)) (200*t.size) := by
  have first : r15CodeCounted r15CodeNumF r15CodeNumT (lam (ext ρ0 r15CodeNumT) r15CodeNumBody)
      (r15CodeCurrySteps r15CodeNumBody) := r15CodeCurryC ρ0 _ _
  have ht (x : Tree) : r15CodeExprCounted (ext (ext ρ0 r15CodeNumT) x)
      (tri (.const tt) (.var (some none)) (.const r15CodeNo2))
      (.fork (.fork tt r15CodeNumT) r15CodeNo2) 4 :=
    r15CodeTriEC (r15CodeEConst _ _) (r15CodeEVar _ _) (r15CodeEConst _ _)
  induction t with
  | leaf =>
    have h := r15CodeFixC first (r15CodeCLam (ρ := ext ρ0 r15CodeNumT) (r15CodeEApp (ht .leaf) (r15CodeEVar _ none)
      (show r15CodeCounted _ .leaf tt 1 from ⟨1, .tleaf _ _ _, by omega⟩)))
    obtain ⟨n, hn, hB⟩ := h
    refine ⟨n, hn, ?_⟩
    simp only [r15CodeCurrySteps, r15CodeNumBody, r15CodeAbsSteps, abs, tri, overhead] at hB
    simp only [Tree.size]; omega
  | stem t ih =>
    have h := r15CodeFixC first (r15CodeCLam (ρ := ext ρ0 r15CodeNumT) (r15CodeEApp (ht (.stem t)) (r15CodeEVar _ none)
      (r15CodeTStemC ih)))
    obtain ⟨n, hn, hB⟩ := h
    refine ⟨n, hn, ?_⟩
    simp only [r15CodeCurrySteps, r15CodeNumBody, r15CodeAbsSteps, abs, tri, overhead] at hB
    simp only [Tree.size]; omega
  | fork a b iha ihb =>
    have h := r15CodeFixC first (r15CodeCLam (ρ := ext ρ0 r15CodeNumT) (r15CodeEApp (ht (.fork a b)) (r15CodeEVar _ none)
      (show r15CodeCounted _ (.fork a b) ff 3 from ⟨3, .tfork (.k _ _) (.k _ _), by omega⟩)))
    obtain ⟨n, hn, hB⟩ := h
    refine ⟨n, hn, ?_⟩
    simp only [r15CodeCurrySteps, r15CodeNumBody, r15CodeAbsSteps, abs, tri, overhead] at hB
    simp only [Tree.size]; omega

def r15CodeOpBody : Expr (Option (Option Empty)) :=
  .app (r15CodeSelectE (.app (.const (r15CodeExactT 15)) (.var (some none)))
    (.const (r15CodeExactT 0))
    (r15CodeSelectE (.app (.const (r15CodeExactT 16)) (.var (some none)))
      (.const (r15CodeExactT 0)) (.const r15CodeNo))) (.var none)
def r15CodeOpPair : Tree := lam ρ0 (abs r15CodeOpBody)
def r15CodeOpT : Tree := .fork (.fork ff r15CodeNo) r15CodeOpPair

def r15CodeArgsBody : Expr (Option (Option (Option Empty))) :=
  .app (r15CodeSelectE (.app (.const r15CodeOpT) (.var (some none)))
    (.var (some (some none))) (.const r15CodeNo)) (.var none)
def r15CodeArgsF : Tree := lam ρ0 (abs (abs r15CodeArgsBody))

def r15CodePayloadBody : Expr (Option (Option Empty)) :=
  .app (tri (.const ff) (.const r15CodeNo)
    (.app (.const r15CodeArgsF) (.var (some none)))) (.var none)
def r15CodePayloadF : Tree := lam ρ0 (abs r15CodePayloadBody)

def r15CodeForkBody : Expr (Option (Option (Option Empty))) :=
  .app (r15CodeSelectE (.app (.const (r15CodeExactT 14)) (.var (some none)))
    (.const r15CodeNumT)
    (r15CodeSelectE (.app (.const (r15CodeExactT 3)) (.var (some none)))
      (.app (.const r15CodePayloadF) (.var (some (some none)))) (.const r15CodeNo))) (.var none)
def r15CodeForkF : Tree := lam ρ0 (abs (abs r15CodeForkBody))

def r15CodeValidateBody : Expr (Option (Option Empty)) :=
  .app (tri (.const ff) (.const r15CodeNo)
    (.app (.const r15CodeForkF) (.var (some none)))) (.var none)
def r15CodeValidateF : Tree := lam ρ0 (abs r15CodeValidateBody)
def r15CodeValidateT : Tree := fixOf r15CodeValidateF

theorem r15CodeSize_pos (t : Tree) : 1 ≤ t.size := by
  cases t <;> simp only [Tree.size] <;> omega

theorem r15CodeOpPairC (tag tail : Tree) :
    r15CodeCounted (lam (ext ρ0 tag) r15CodeOpBody) tail
      (r15CodeBit (r15CodeOpFlag (.fork tag tail))) 88 := by
  let ρ := ext (ext ρ0 tag) tail
  let selected := if decide (tag = num 15) then r15CodeExactT 0
    else if decide (tag = num 16) then r15CodeExactT 0 else r15CodeNo
  have hc : r15CodeCounted selected tail (r15CodeBit (r15CodeOpFlag (.fork tag tail))) 3 := by
    by_cases h15 : tag = num 15 <;> by_cases h16 : tag = num 16
    · by_cases ht : tail = .leaf <;>
        simpa [selected, r15CodeOpFlag, h15, r15CodeBit, num, ht] using r15CodeExactC 0 tail
    · by_cases ht : tail = .leaf <;>
        simpa [selected, r15CodeOpFlag, h15, r15CodeBit, num, ht] using r15CodeExactC 0 tail
    · by_cases ht : tail = .leaf <;>
        simpa [selected, r15CodeOpFlag, h15, h16, r15CodeBit, num, ht] using r15CodeExactC 0 tail
    · simpa [selected, r15CodeOpFlag, h15, h16, r15CodeBit, r15CodeNo] using
        r15CodeCounted_mono (r15CodeKC ff tail) (show 1 ≤ 3 by omega)
  have h := r15CodeCLam (ρ := ext ρ0 tag) (r15CodeEApp
    (r15CodeSelectEC (decide (tag = num 15))
      (r15CodeEApp (r15CodeEConst ρ _) (r15CodeEVar ρ (some none)) (r15CodeExactC 15 tag))
      (r15CodeEConst ρ _)
      (r15CodeSelectEC (decide (tag = num 16))
        (r15CodeEApp (r15CodeEConst ρ _) (r15CodeEVar ρ (some none)) (r15CodeExactC 16 tag))
        (r15CodeEConst ρ _) (r15CodeEConst ρ _))) (r15CodeEVar ρ none) hc)
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeSelectE, tri, overhead] at hB
  omega

theorem r15CodeOpC (t : Tree) : r15CodeCounted r15CodeOpT t (r15CodeBit (r15CodeOpFlag t)) 300 := by
  cases t with
  | leaf => exact ⟨1, .tleaf _ _ _, by omega⟩
  | stem t => exact ⟨2, .tstem (.k _ _), by omega⟩
  | fork tag tail =>
    exact r15CodeCounted_mono
      (r15CodeTForkC (r15CodeCurryC ρ0 r15CodeOpBody tag) (r15CodeOpPairC tag tail))
      (by decide)

theorem r15CodeArgsC {rec a : Tree} {B : Nat}
    (hr : r15CodeCounted rec a (r15CodeBit (r15CodeRecognize a)) B) (op : Tree) :
    r15CodeCounted (lam (ext (ext ρ0 rec) op) r15CodeArgsBody) a
      (r15CodeBit (if r15CodeOpFlag op then r15CodeRecognize a else false)) (B+328) := by
  let ρ := ext (ext (ext ρ0 rec) op) a
  have hc : r15CodeCounted (if r15CodeOpFlag op then rec else r15CodeNo) a
      (r15CodeBit (if r15CodeOpFlag op then r15CodeRecognize a else false)) (B+1) := by
    cases h : r15CodeOpFlag op
    · exact r15CodeCounted_mono (r15CodeKC ff a) (by omega)
    · exact r15CodeCounted_mono hr (by omega)
  have h := r15CodeCLam (ρ := ext (ext ρ0 rec) op) (r15CodeEApp
    (r15CodeSelectEC (r15CodeOpFlag op)
      (r15CodeEApp (r15CodeEConst ρ _) (r15CodeEVar ρ (some none)) (r15CodeOpC op))
      (r15CodeEVar ρ (some (some none))) (r15CodeEConst ρ _))
    (r15CodeEVar ρ none) hc)
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeSelectE, tri, overhead] at hB
  omega

def r15CodePayloadFlag : Tree → Bool
  | .fork op a => if r15CodeOpFlag op then r15CodeRecognize a else false
  | _ => false

def r15CodePayloadBudget : Tree → Nat
  | .fork _ a => 10000*a.size+672
  | _ => 1000

theorem r15CodePayloadLeafC (rec : Tree) :
    r15CodeCounted (lam (ext ρ0 rec) r15CodePayloadBody) .leaf ff 1000 := by
  have h := r15CodeCLam (ρ := ext ρ0 rec) (r15CodeEApp
    (r15CodeTriEC (r15CodeEConst _ ff) (r15CodeEConst _ r15CodeNo)
      (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none))
        (r15CodeCurryC ρ0 (abs r15CodeArgsBody) rec))) (r15CodeEVar _ none)
    (show r15CodeCounted _ .leaf ff 1 from ⟨1, .tleaf _ _ _, by omega⟩))
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeCurrySteps, r15CodeAbsSteps, abs, r15CodeArgsBody,
    r15CodeSelectE, tri, overhead] at hB
  omega

theorem r15CodePayloadStemC (rec p : Tree) :
    r15CodeCounted (lam (ext ρ0 rec) r15CodePayloadBody) (.stem p) ff 1000 := by
  have h := r15CodeCLam (ρ := ext ρ0 rec) (r15CodeEApp
    (r15CodeTriEC (r15CodeEConst _ ff) (r15CodeEConst _ r15CodeNo)
      (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none))
        (r15CodeCurryC ρ0 (abs r15CodeArgsBody) rec))) (r15CodeEVar _ none)
    (show r15CodeCounted _ (.stem p) ff 2 from ⟨2, .tstem (.k _ _), by omega⟩))
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeCurrySteps, r15CodeAbsSteps, abs, r15CodeArgsBody,
    r15CodeSelectE, tri, overhead] at hB
  omega

theorem r15CodePayloadForkC {rec a : Tree} {B : Nat}
    (hr : r15CodeCounted rec a (r15CodeBit (r15CodeRecognize a)) B) (op : Tree) :
    r15CodeCounted (lam (ext ρ0 rec) r15CodePayloadBody) (.fork op a)
      (r15CodeBit (r15CodePayloadFlag (.fork op a))) (B+672) := by
  have h := r15CodeCLam (ρ := ext ρ0 rec) (r15CodeEApp
    (r15CodeTriEC (r15CodeEConst _ ff) (r15CodeEConst _ r15CodeNo)
      (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none))
        (r15CodeCurryC ρ0 (abs r15CodeArgsBody) rec))) (r15CodeEVar _ none)
    (r15CodeTForkC (r15CodeCurryC (ext ρ0 rec) r15CodeArgsBody op) (r15CodeArgsC hr op)))
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeCurrySteps, r15CodeAbsSteps, abs, r15CodeArgsBody,
    r15CodeSelectE, tri, overhead] at hB
  set_option maxRecDepth 4096 in
    omega

theorem r15CodeForkBodyC (rec tag p : Tree)
    (hp : r15CodeCounted (lam (ext ρ0 rec) r15CodePayloadBody) p
      (r15CodeBit (r15CodePayloadFlag p)) (r15CodePayloadBudget p)) :
    r15CodeCounted (lam (ext (ext ρ0 rec) tag) r15CodeForkBody) p
      (r15CodeBit (r15CodeRecognize (.fork tag p)))
      (max (200*p.size) (r15CodePayloadBudget p)+134) := by
  let ρ := ext (ext (ext ρ0 rec) tag) p
  let selected := if decide (tag = num 14) then r15CodeNumT
    else if decide (tag = num 3) then lam (ext ρ0 rec) r15CodePayloadBody else r15CodeNo
  have hr : r15CodeRecognize (.fork tag p) =
      (if tag = num 14 then r15CodeIsNum p
       else if tag = num 3 then r15CodePayloadFlag p else false) := by
    cases p <;> simp [r15CodeRecognize, r15CodePayloadFlag]
  have hc : r15CodeCounted selected p (r15CodeBit (r15CodeRecognize (.fork tag p)))
      (max (200*p.size) (r15CodePayloadBudget p)) := by
    rw [hr]
    by_cases h14 : tag = num 14
    · simpa [selected, h14] using
        r15CodeCounted_mono (r15CodeNumC p) (Nat.le_max_left (200*p.size) (r15CodePayloadBudget p))
    · by_cases h3 : tag = num 3
      · have hh := r15CodeCounted_mono hp (Nat.le_max_right (200*p.size) _)
        simpa [selected, h14, h3, irs14Num_eq] using hh
      · have hs := r15CodeSize_pos p
        have hm := Nat.le_max_left (200*p.size) (r15CodePayloadBudget p)
        simpa [selected, h14, h3, r15CodeBit, r15CodeNo] using
          r15CodeCounted_mono (r15CodeKC ff p) (show 1 ≤ max (200*p.size) (r15CodePayloadBudget p) by omega)
  have h := r15CodeCLam (ρ := ext (ext ρ0 rec) tag) (r15CodeEApp
    (r15CodeSelectEC (decide (tag = num 14))
      (r15CodeEApp (r15CodeEConst ρ _) (r15CodeEVar ρ (some none)) (r15CodeExactC 14 tag))
      (r15CodeEConst ρ _)
      (r15CodeSelectEC (decide (tag = num 3))
        (r15CodeEApp (r15CodeEConst ρ _) (r15CodeEVar ρ (some none)) (r15CodeExactC 3 tag))
        (r15CodeEApp (r15CodeEConst ρ _) (r15CodeEVar ρ (some (some none)))
          (r15CodeCurryC ρ0 r15CodePayloadBody rec)) (r15CodeEConst ρ _)))
    (r15CodeEVar ρ none) hc)
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeCurrySteps, r15CodeAbsSteps, abs, r15CodePayloadBody,
    tri, overhead, r15CodeSelectE] at hB
  omega

theorem r15CodeValidatorForkC (rec tag p : Tree)
    (hp : r15CodeCounted (lam (ext ρ0 rec) r15CodePayloadBody) p
      (r15CodeBit (r15CodePayloadFlag p)) (r15CodePayloadBudget p)) :
    r15CodeCounted (lam (ext ρ0 rec) r15CodeValidateBody) (.fork tag p)
      (r15CodeBit (r15CodeRecognize (.fork tag p)))
      (max (200*p.size) (r15CodePayloadBudget p)+781) := by
  have h := r15CodeCLam (ρ := ext ρ0 rec) (r15CodeEApp
    (r15CodeTriEC (r15CodeEConst _ ff) (r15CodeEConst _ r15CodeNo)
      (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none))
        (r15CodeCurryC ρ0 (abs r15CodeForkBody) rec))) (r15CodeEVar _ none)
    (r15CodeTForkC (r15CodeCurryC (ext ρ0 rec) r15CodeForkBody tag) (r15CodeForkBodyC rec tag p hp)))
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeCurrySteps, r15CodeAbsSteps, abs, r15CodeForkBody,
    r15CodeSelectE, tri, overhead] at hB
  omega

/-- Total recognition of EVERY finite input tree with an explicit closed step
bound. This does not assume that the received tree is source syntax. -/
theorem r15CodeValidateC (t : Tree) :
    r15CodeCounted r15CodeValidateT t (r15CodeBit (r15CodeRecognize t)) (10000*t.size) := by
  have first : r15CodeCounted r15CodeValidateF r15CodeValidateT
      (lam (ext ρ0 r15CodeValidateT) r15CodeValidateBody) 61 :=
    r15CodeCurryC ρ0 r15CodeValidateBody _
  cases t with
  | leaf =>
    have h := r15CodeFixC first (r15CodeCLam (ρ := ext ρ0 r15CodeValidateT) (r15CodeEApp
      (r15CodeTriEC (r15CodeEConst _ _) (r15CodeEConst _ _)
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none))
          (r15CodeCurryC ρ0 (abs r15CodeForkBody) r15CodeValidateT))) (r15CodeEVar _ none)
      (show r15CodeCounted _ .leaf ff 1 from ⟨1, .tleaf _ _ _, by omega⟩)))
    obtain ⟨n, hn, hB⟩ := h
    refine ⟨n, hn, ?_⟩
    simp only [r15CodeCurrySteps, r15CodeAbsSteps, abs, r15CodeForkBody, r15CodeValidateBody,
      r15CodeSelectE, tri, overhead] at hB
    simp only [Tree.size]
    set_option maxRecDepth 4096 in
      omega
  | stem a =>
    have h := r15CodeFixC first (r15CodeCLam (ρ := ext ρ0 r15CodeValidateT) (r15CodeEApp
      (r15CodeTriEC (r15CodeEConst _ _) (r15CodeEConst _ _)
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none))
          (r15CodeCurryC ρ0 (abs r15CodeForkBody) r15CodeValidateT))) (r15CodeEVar _ none)
      (show r15CodeCounted _ (.stem a) ff 2 from ⟨2, .tstem (.k _ _), by omega⟩)))
    obtain ⟨n, hn, hB⟩ := h
    refine ⟨n, hn, ?_⟩
    simp only [r15CodeCurrySteps, r15CodeAbsSteps, abs, r15CodeForkBody, r15CodeValidateBody,
      r15CodeSelectE, tri, overhead] at hB
    simp only [Tree.size]
    set_option maxRecDepth 4096 in
      omega
  | fork tag p =>
    have hp : r15CodeCounted (lam (ext ρ0 r15CodeValidateT) r15CodePayloadBody) p
        (r15CodeBit (r15CodePayloadFlag p)) (r15CodePayloadBudget p) := by
      cases p with
      | leaf => exact r15CodePayloadLeafC _
      | stem a => exact r15CodePayloadStemC _ _
      | fork op a => exact r15CodePayloadForkC (r15CodeValidateC a) op
    apply r15CodeCounted_mono (r15CodeFixC first (r15CodeValidatorForkC _ tag p hp))
    have hs := r15CodeSize_pos tag
    have hpS := r15CodeSize_pos p
    cases p <;> simp only [r15CodePayloadBudget, Tree.size] <;> omega
termination_by t.size
decreasing_by simp only [Tree.size]; omega

theorem r15CodeValidate_accept (t : Tree) :
    Eval r15CodeValidateT t tt ↔ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) := by
  constructor
  · intro h
    have he := h.det (r15CodeCounted_eval (r15CodeValidateC t))
    cases hr : r15CodeRecognize t
    · simp [hr, r15CodeBit, tt, ff] at he
    · exact (r15CodeRecognize_spec t).mp hr
  · rintro ⟨e, he⟩
    subst t
    simpa [r15CodeRecognize_complete, r15CodeBit] using
      r15CodeCounted_eval (r15CodeValidateC (irs14TmCode (r15CodeSource e)))

def r15CodeCheckedBody : Expr (Option Empty) :=
  .app (r15CodeSelectE (.app (.const r15CodeValidateT) (.var none))
    (.const r15CodeTransform) (.const (.fork .leaf .leaf))) (.var none)
def r15CodeChecked : Tree := lam ρ0 r15CodeCheckedBody

theorem r15CodeChecked_valid (e : r15CodeNat) (δ : Nat → Tree) :
    Eval r15CodeChecked (irs14TmCode (r15CodeSource e))
      (.fork (irs14TmCode (r15CodeFolded e)) (irs14FullC δ (r15CodeFolded e))) := by
  apply lam_spec
  exact Ev.app (r15CodeSelectE_true
    (Ev.app (.const _) (.var none) ((r15CodeValidate_accept _).mpr ⟨e, rfl⟩))
    (.const _) (.const _)) (.var none) (r15CodeTransform_exact e δ)

theorem r15CodeChecked_reject (t : Tree)
    (hbad : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e)) :
    Eval r15CodeChecked t .leaf := by
  have hr : r15CodeRecognize t = false := by
    cases h : r15CodeRecognize t
    · rfl
    · exact False.elim (hbad ((r15CodeRecognize_spec t).mp h))
  have hv : Eval r15CodeValidateT t ff := by
    simpa [hr, r15CodeBit] using r15CodeCounted_eval (r15CodeValidateC t)
  apply lam_spec
  exact Ev.app (r15CodeSelectE_false (Ev.app (.const _) (.var none) hv)
    (.const _) (.const _)) (.var none) (Eval.k _ _)

theorem r15CodeChecked_total (t : Tree) : ∃ r, Eval r15CodeChecked t r := by
  cases h : r15CodeRecognize t
  · exact ⟨.leaf, r15CodeChecked_reject t (fun he => by
      have ht := (r15CodeRecognize_spec t).mpr he; simp_all)⟩
  · obtain ⟨e, he⟩ := (r15CodeRecognize_spec t).mp h
    subst t
    exact ⟨_, r15CodeChecked_valid e (fun _ => .leaf)⟩

/-- A malformed input cannot masquerade as a returned code pair. -/
theorem r15CodeChecked_noFalseAccept (t ast exe : Tree)
    (h : Eval r15CodeChecked t (.fork ast exe)) :
    ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) := by
  apply Classical.byContradiction
  intro hbad
  have he := h.det (r15CodeChecked_reject t hbad)
  cases he

end TreeCalculus

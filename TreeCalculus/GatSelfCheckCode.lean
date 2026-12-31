/-
# The self-describing loop, stage 2: a coding that the theory can take apart

`GatSelfGodel` codes pairs as `2ᵃ (2b + 1)`. Taking such a code apart needs
repeated halving, and the codes of terms grow as towers of exponentials in
their depth. This module replaces the pairing by **Cantor's pairing**, whose
inverse is a plain iteration of one step — exactly what `natrec` computes —
and whose codes, for terms with bounded labels and arities, grow only doubly
exponentially in the depth (one pairing is quadratic in its operands,
`ginPair_le`; codes also grow with the numeric labels and the arity). On top
of it: codes of terms, lists, sorts and contexts, and the list operations
(tail, head, `drop`, lookup) as functions on numbers, each proved to do what
it should on codes. `GatSelfCheck` writes the same functions as terms of the
type theory `giPres`.

**Cantor's pairing.** `⟨a, b⟩ = T(a + b) + b` with `T` the triangular numbers
(`T 0 = 0`, `T (s + 1) = T s + s + 1`; no division). Its inverse is the
`n`-th iterate from `(0, 0)` of the step `(0, y) ↦ (y + 1, 0)`,
`(x + 1, y) ↦ (x, y + 1)`, which walks the diagonals in order
(`ginUnpair`): `ginUnpair (T s + y) = (s - y, y)` for `y ≤ s`
(`ginUnpair_tri`), so `ginUnpair ⟨a, b⟩ = (a, b)` (`ginUnpair_pair`) and the
pairing is injective (`ginPair_inj`). `⟨a, b⟩ ≤ (a + b + 1)²`
(`ginPair_le`).

**Codes.** `var i ↦ 2i`, `op f ts ↦ 2 ⟨f, ⌜ts⌝⟩ + 1` (the same parity
convention as stage 1), lists `[] ↦ 0`, `x :: xs ↦ ⟨⌜x⌝, ⌜xs⌝⟩ + 1`, sorts
`⟨S, ⌜args⌝⟩`, contexts the lists of the codes of their sorts. All injective.

**List operations on codes.** `ginTl n = (ginUnpair (n - 1)).2`,
`ginHd n = (ginUnpair (n - 1)).1`, `ginDrop l i` the `i`-th iterate of
`ginTl` (one `natrec` on `i`), `ginNth l i = ginHd (ginDrop l i)`. On codes:
`ginDrop ⌜xs⌝ i = ⌜xs.drop i⌝` (`ginDrop_code`), `ginDrop ⌜xs⌝ i = 0` exactly
when `i ≥ length xs` (`ginDrop_code_eq_zero`), and `ginNth ⌜xs⌝ i = ⌜xs[i]⌝`
in range (`ginNth_code`).

**The variable rule of `check`, on codes.** `check P (Γ ⊢ var i : A) (.var dΓ)`
is `ginVarB Γ i A && check P (ctx Γ) dΓ` (`ginCheck_var`), where
`ginVarB Γ i A` says that `Γ[i]` exists and is `A`. On codes it is
`ginVarN ⌜Γ⌝ i ⌜A⌝ = if ginDrop ⌜Γ⌝ i = 0 then false else (ginNth ⌜Γ⌝ i = ⌜A⌝)`
(`ginVarN_code`), computed by the internal function `ginVarF` of
`GatSelfCheck`.

* `ginTri`, `ginPair`, `ginStep`, `ginUnpair`, **`ginUnpair_tri`**, **`ginUnpair_pair`**,
  **`ginPair_inj`**, `ginPair_le`   Cantor's pairing and its inverse by iteration
* `ginCodeTm`, `ginCodeL`, `ginCodeList`, `ginCodeSrt`, `ginCodeCtx`, **`ginCodeTm_inj`**,
  `ginCodeL_inj`, `ginCodeList_inj`, **`ginCodeSrt_inj`**, `ginCodeCtx_inj`   the codes
* `ginTl`, `ginHd`, `ginDrop`, `ginNth`, `ginTl_code`, **`ginDrop_code`**,
  **`ginDrop_code_eq_zero`**, **`ginNth_code`**   list operations on codes
* `ginVarB`, `ginVarN`, **`ginCheck_var`**, **`ginVarN_code`**   the variable rule of `check`
* `ginCode_chain3`, `giCode_chain3`   sizes: `op 0 [op 0 [op 0 []]]` has Cantor code 4691
                                  and stage 1 code `2³⁷ + 3`; one level deeper the Cantor
                                  code is below `2⁴⁸`, the stage 1 code above `2^(2³⁷)`

Not proved here. Decoding terms (only lists are taken apart, which is what
lookup needs). Codes are still numbers written in unary inside the theory
(`succⁿ 0`), so the numeral of a code of depth `d` has about `2^(4^d)` nodes for the
fixed-label unary chain `op 0 [op 0 [⋯]]` (labels and arity add to this):
the growth is doubly exponential instead of a tower, not polynomial. No
coding of derivations.
-/
import TreeCalculus.GatCore
import TreeCalculus.GatSelfGodel

namespace TreeCalculus
namespace Gat

/-! ## Cantor's pairing -/

/-- The triangular numbers, `T (s + 1) = T s + s + 1`. -/
def ginTri : Nat → Nat
  | 0 => 0
  | s + 1 => ginTri s + s + 1

/-- **Cantor's pairing** `⟨a, b⟩ = T(a + b) + b`. -/
def ginPair (a b : Nat) : Nat := ginTri (a + b) + b

/-- One step along the diagonals: `(0, y) ↦ (y + 1, 0)`, `(x + 1, y) ↦ (x, y + 1)`. -/
def ginStep (p : Nat × Nat) : Nat × Nat :=
  match p.1 with
  | 0 => (p.2 + 1, 0)
  | x + 1 => (x, p.2 + 1)

/-- **The inverse of the pairing**: the `n`-th pair along the diagonals. -/
def ginUnpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => ginStep (ginUnpair n)

/-- **The `y`-th pair of the `s`-th diagonal is `(s - y, y)`.** -/
theorem ginUnpair_tri (s : Nat) : ∀ y, y ≤ s → ginUnpair (ginTri s + y) = (s - y, y) := by
  induction s with
  | zero =>
    intro y hy
    have : y = 0 := by omega
    subst this
    rfl
  | succ s ih =>
    intro y hy
    induction y with
    | zero =>
      show ginStep (ginUnpair (ginTri s + s)) = (s + 1 - 0, 0)
      rw [ih s (Nat.le_refl s), Nat.sub_self]
      rfl
    | succ y ihy =>
      show ginStep (ginUnpair (ginTri (s + 1) + y)) = (s + 1 - (y + 1), y + 1)
      rw [ihy (by omega), show s + 1 - y = (s - y) + 1 by omega]
      show (s - y, y + 1) = (s + 1 - (y + 1), y + 1)
      rw [show s + 1 - (y + 1) = s - y by omega]

/-- **Unpairing inverts pairing.** -/
theorem ginUnpair_pair (a b : Nat) : ginUnpair (ginPair a b) = (a, b) := by
  unfold ginPair
  rw [ginUnpair_tri (a + b) b (by omega), show a + b - b = a by omega]

/-- **Cantor's pairing is injective.** -/
theorem ginPair_inj {a b c d : Nat} (h : ginPair a b = ginPair c d) : a = c ∧ b = d := by
  have h1 := ginUnpair_pair a b
  rw [h, ginUnpair_pair] at h1
  exact ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h1).2.symm⟩

theorem ginTri_two (s : Nat) : 2 * ginTri s = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show 2 * (ginTri s + s + 1) = (s + 1) * (s + 1 + 1)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ih ⊢
    omega

/-- Cantor codes are at most quadratic: `⟨a, b⟩ ≤ (a + b + 1)²`. -/
theorem ginPair_le (a b : Nat) : ginPair a b ≤ (a + b + 1) * (a + b + 1) := by
  have h := ginTri_two (a + b)
  have h2 : (a + b + 1) * (a + b + 1) = (a + b) * (a + b + 1) + (a + b + 1) :=
    Nat.succ_mul (a + b) (a + b + 1)
  unfold ginPair
  omega

/-! ## Codes of terms, lists, sorts and contexts -/

mutual
/-- **The code of a term**: `var i ↦ 2i`, `op f ts ↦ 2 ⟨f, ⌜ts⌝⟩ + 1`. -/
def ginCodeTm : Tm → Nat
  | .var i => 2 * i
  | .op f ts => 2 * ginPair f (ginCodeL ts) + 1
/-- The code of a list of terms: `[] ↦ 0`, `t :: ts ↦ ⟨⌜t⌝, ⌜ts⌝⟩ + 1`. -/
def ginCodeL : List Tm → Nat
  | [] => 0
  | t :: ts => ginPair (ginCodeTm t) (ginCodeL ts) + 1
end

mutual
/-- **The coding of terms is injective.** -/
theorem ginCodeTm_inj : ∀ (s t : Tm), ginCodeTm s = ginCodeTm t → s = t
  | .var i, .var j, h => by
    simp only [ginCodeTm] at h
    exact congrArg Tm.var (by omega)
  | .var i, .op g us, h => by
    simp only [ginCodeTm] at h
    omega
  | .op f ts, .var j, h => by
    simp only [ginCodeTm] at h
    omega
  | .op f ts, .op g us, h => by
    simp only [ginCodeTm] at h
    obtain ⟨h1, h2⟩ := ginPair_inj (a := f) (b := ginCodeL ts) (c := g) (d := ginCodeL us)
      (by omega)
    rw [h1, ginCodeL_inj ts us h2]
theorem ginCodeL_inj : ∀ (ss ts : List Tm), ginCodeL ss = ginCodeL ts → ss = ts
  | [], [], _ => rfl
  | [], t :: ts, h => by simp only [ginCodeL] at h; omega
  | s :: ss, [], h => by simp only [ginCodeL] at h; omega
  | s :: ss, t :: ts, h => by
    simp only [ginCodeL] at h
    obtain ⟨h1, h2⟩ := ginPair_inj (by omega : ginPair (ginCodeTm s) (ginCodeL ss) =
      ginPair (ginCodeTm t) (ginCodeL ts))
    rw [ginCodeTm_inj s t h1, ginCodeL_inj ss ts h2]
end

/-- The code of a list, given the codes of its entries: `[] ↦ 0`,
`x :: xs ↦ ⟨⌜x⌝, ⌜xs⌝⟩ + 1`. -/
def ginCodeList {α : Type} (c : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => ginPair (c x) (ginCodeList c xs) + 1

theorem ginCodeList_inj {α : Type} {c : α → Nat} (hc : ∀ x y, c x = c y → x = y) :
    ∀ (xs ys : List α), ginCodeList c xs = ginCodeList c ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by simp only [ginCodeList] at h; omega
  | x :: xs, [], h => by simp only [ginCodeList] at h; omega
  | x :: xs, y :: ys, h => by
    simp only [ginCodeList] at h
    obtain ⟨h1, h2⟩ := ginPair_inj (by omega : ginPair (c x) (ginCodeList c xs) =
      ginPair (c y) (ginCodeList c ys))
    rw [hc x y h1, ginCodeList_inj hc xs ys h2]

/-- The code of a sort `S(ts)`: `⟨S, ⌜ts⌝⟩`. -/
def ginCodeSrt (A : Srt) : Nat := ginPair A.sym (ginCodeL A.args)

/-- **Sorts are coded injectively.** -/
theorem ginCodeSrt_inj (A B : Srt) (h : ginCodeSrt A = ginCodeSrt B) : A = B := by
  obtain ⟨h1, h2⟩ := ginPair_inj h
  cases A
  cases B
  simp only at h1 h2
  rw [h1, ginCodeL_inj _ _ h2]

/-- The code of a context: the list of the codes of its sorts. -/
def ginCodeCtx (Γ : Ctx) : Nat := ginCodeList ginCodeSrt Γ

theorem ginCodeCtx_inj (Γ Δ : Ctx) (h : ginCodeCtx Γ = ginCodeCtx Δ) : Γ = Δ :=
  ginCodeList_inj ginCodeSrt_inj Γ Δ h

/-! ## List operations on codes -/

/-- The tail of a coded list (`0` on the empty list). -/
def ginTl (n : Nat) : Nat := (ginUnpair (n - 1)).2
/-- The head of a coded list (`0` on the empty list). -/
def ginHd (n : Nat) : Nat := (ginUnpair (n - 1)).1

/-- `i` tails, by recursion on `i`. -/
def ginDrop (l : Nat) : Nat → Nat
  | 0 => l
  | i + 1 => ginTl (ginDrop l i)

/-- The `i`-th entry of a coded list. -/
def ginNth (l i : Nat) : Nat := ginHd (ginDrop l i)

theorem ginTl_code {α : Type} (c : α → Nat) :
    ∀ xs : List α, ginTl (ginCodeList c xs) = ginCodeList c xs.tail
  | [] => rfl
  | x :: xs => by
    simp only [ginTl, ginCodeList, Nat.add_sub_cancel, ginUnpair_pair, List.tail_cons]

theorem ginHd_code {α : Type} (c : α → Nat) (x : α) (xs : List α) :
    ginHd (ginCodeList c (x :: xs)) = c x := by
  simp only [ginHd, ginCodeList, Nat.add_sub_cancel, ginUnpair_pair]

/-- **`drop` on codes.** -/
theorem ginDrop_code {α : Type} (c : α → Nat) (xs : List α) :
    ∀ i, ginDrop (ginCodeList c xs) i = ginCodeList c (xs.drop i)
  | 0 => rfl
  | i + 1 => by
    show ginTl (ginDrop (ginCodeList c xs) i) = _
    rw [ginDrop_code c xs i, ginTl_code, List.tail_drop]

theorem ginCodeList_eq_zero {α : Type} (c : α → Nat) :
    ∀ xs : List α, ginCodeList c xs = 0 ↔ xs = []
  | [] => by simp [ginCodeList]
  | x :: xs => by simp [ginCodeList]

/-- **The `i`-th tail of a coded list is `0` exactly when `i` is out of range.** -/
theorem ginDrop_code_eq_zero {α : Type} (c : α → Nat) (xs : List α) (i : Nat) :
    ginDrop (ginCodeList c xs) i = 0 ↔ xs.length ≤ i := by
  rw [ginDrop_code, ginCodeList_eq_zero, List.drop_eq_nil_iff]

/-- **Lookup on codes**: in range, `ginNth ⌜xs⌝ i = ⌜xs[i]⌝`. -/
theorem ginNth_code {α : Type} (c : α → Nat) (xs : List α) (i : Nat) (h : i < xs.length) :
    ginNth (ginCodeList c xs) i = c xs[i] := by
  unfold ginNth
  rw [ginDrop_code, List.drop_eq_getElem_cons h, ginHd_code]

/-! ## The variable rule of `check`, on codes -/

/-- `Γ[i]` exists and is `A`: the test `check` makes at a variable. -/
def ginVarB (Γ : Ctx) (i : Nat) (A : Srt) : Bool :=
  match Γ[i]? with
  | some B => B.beq A
  | none => false

/-- **The variable rule of `check`**: a variable node is accepted exactly when
`Γ[i]` is `A` and the context derivation is. -/
theorem ginCheck_var (P : Pres) (Γ : Ctx) (i : Nat) (A : Srt) (dΓ : Deriv) :
    check P (.tm Γ (.var i) A) (.var dΓ) = (ginVarB Γ i A && check P (.ctx Γ) dΓ) := by
  unfold ginVarB
  cases h : Γ[i]? <;> simp [check, h]

/-- The same test on codes: the `i`-th tail is non-empty and its head is the
code of `A`. -/
def ginVarN (cΓ i cA : Nat) : Bool :=
  if ginDrop cΓ i = 0 then false else decide (ginNth cΓ i = cA)

/-- **The test on codes is the test on syntax.** -/
theorem ginVarN_code (Γ : Ctx) (i : Nat) (A : Srt) :
    ginVarN (ginCodeCtx Γ) i (ginCodeSrt A) = ginVarB Γ i A := by
  unfold ginVarN ginVarB ginCodeCtx
  by_cases h : i < Γ.length
  · have h0 : ¬ ginDrop (ginCodeList ginCodeSrt Γ) i = 0 := by
      rw [ginDrop_code_eq_zero]; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ginNth_code _ _ _ h, List.getElem?_eq_getElem h]
    simp only
    cases hb : Γ[i].beq A with
    | true =>
      rw [(Srt.beq_iff _ _).1 hb]
      simp
    | false =>
      have hne : Γ[i] ≠ A := fun e => by rw [e] at hb; rw [(Srt.beq_iff A A).2 rfl] at hb; cases hb
      have : ginCodeSrt Γ[i] ≠ ginCodeSrt A := fun e => hne (ginCodeSrt_inj _ _ e)
      simp [this]
  · have h0 : ginDrop (ginCodeList ginCodeSrt Γ) i = 0 := by
      rw [ginDrop_code_eq_zero]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), List.getElem?_eq_none (by omega)]

/-! ## Sizes -/

/-- `op 0 [op 0 [op 0 []]]` has Cantor code 4691 … -/
theorem ginCode_chain3 : ginCodeTm (.op 0 [.op 0 [.op 0 []]]) = 4691 := by decide +kernel

/-- … and stage 1 code `2³⁷ + 3` (`GatSelfGodel`); the stage 1 code of
`op 0 [op 0 [op 0 [op 0 []]]]` is then `2 · 2^(2³⁷ + 3) + 1`, its Cantor code
`2 · ⟨0, T 4691 + 1⟩ + 1 < 2⁴⁸`. -/
theorem giCode_chain3 : giCodeTm (.op 0 [.op 0 [.op 0 []]]) = 2 ^ 37 + 3 := by decide +kernel

end Gat
end TreeCalculus

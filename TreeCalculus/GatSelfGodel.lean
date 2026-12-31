/-
# The self-describing loop, stage 1: a Gödel numbering of GAT syntax

The syntax of GATs (`GatCore`: terms, sorts, contexts, declarations,
presentations, judgements) coded by natural numbers, injectively, with a
decoder for terms. `GatSelfCode` turns the codes into numerals of the type
theory `giPres`.

Pairs are coded by `⟨a, b⟩ = 2ᵃ (2b + 1)` (`giPair`), which is injective and
never `0`. A term is coded by `var i ↦ 2i` and `op f ts ↦ 2 ⟨f, ⌜ts⌝⟩ + 1`, a
list by `[] ↦ 0` and `t :: ts ↦ ⟨⌜t⌝, ⌜ts⌝⟩`; sorts are `⟨S, ⌜args⌝⟩`, and
declarations and judgements are pairs of a tag and their parts.

* `giPair`, **`giPair_inj`**, `giPair_pos`, `giPair_lt_left`, `giPair_lt_right`   the pairing
* `giCodeTm`, `giCodeL`, **`giCodeTm_inj`**, `giCodeL_inj`   terms and lists of terms
* `giCodeList`, `giCodeList_inj`, `giCodeSrt`, `giCodeCtx`, `giCodeDecl`, `giCodePres`, `giCodeJ`
  and **their injectivity**       sorts, contexts, declarations, presentations, judgements
* `giUnpair`, `giUnpair_pair`, `giDecTm`, `giDecL`, **`giDecTm_code`**
                                  decoding: `giDecTm d (giCodeTm t) = some t` for any fuel
                                  `d > giCodeTm t`

Not proved here. Derivation trees (`Deriv`) are not coded. Codes grow
faster than exponentially with the depth of a term: for `tₖ₊₁ = op 0 [tₖ]` the
codes satisfy `cₖ₊₁ = 4 · 2^cₖ + 3`, a tower of exponentials, so only small
terms have numerals of manageable size. Decoding is given for terms only
(and is total only with enough fuel); sorts, declarations and judgements are
shown injective but not decoded.
-/
import TreeCalculus.GatCore

namespace TreeCalculus
namespace Gat

/-! ## Pairing -/

/-- The pairing `⟨a, b⟩ = 2ᵃ (2b + 1)`. -/
def giPair (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

theorem giTwoPow_pos : ∀ a : Nat, 0 < 2 ^ a
  | 0 => by decide
  | a + 1 => by rw [Nat.pow_succ]; have := giTwoPow_pos a; omega

theorem giLt_twoPow : ∀ a : Nat, a < 2 ^ a
  | 0 => by decide
  | a + 1 => by rw [Nat.pow_succ]; have := giLt_twoPow a; have := giTwoPow_pos a; omega

theorem giPair_succ (a b : Nat) : giPair (a + 1) b = 2 * giPair a b := by
  unfold giPair
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]

theorem giPair_zero (b : Nat) : giPair 0 b = 2 * b + 1 := by
  unfold giPair
  rw [Nat.pow_zero, Nat.one_mul]

theorem giPair_ge_left (a b : Nat) : 2 ^ a ≤ giPair a b := by
  unfold giPair
  rw [Nat.mul_succ]
  omega

theorem giPair_ge_right (a b : Nat) : 2 * b + 1 ≤ giPair a b := by
  have h := Nat.mul_le_mul_right (2 * b + 1) (giTwoPow_pos a)
  unfold giPair
  omega

theorem giPair_pos (a b : Nat) : 0 < giPair a b := by
  have := giPair_ge_right a b
  omega

theorem giPair_lt_left (a b : Nat) : a < giPair a b :=
  Nat.lt_of_lt_of_le (giLt_twoPow a) (giPair_ge_left a b)

theorem giPair_lt_right (a b : Nat) : b < giPair a b := by
  have := giPair_ge_right a b
  omega

/-- **The pairing is injective.** -/
theorem giPair_inj : ∀ (a b c d : Nat), giPair a b = giPair c d → a = c ∧ b = d
  | 0, b, 0, d, h => by
    rw [giPair_zero, giPair_zero] at h
    exact ⟨rfl, by omega⟩
  | 0, b, c + 1, d, h => by
    rw [giPair_zero, giPair_succ] at h
    omega
  | a + 1, b, 0, d, h => by
    rw [giPair_zero, giPair_succ] at h
    omega
  | a + 1, b, c + 1, d, h => by
    rw [giPair_succ, giPair_succ] at h
    obtain ⟨h1, h2⟩ := giPair_inj a b c d (by omega)
    exact ⟨by rw [h1], h2⟩

/-! ## Coding GAT syntax -/

mutual
/-- **The code of a term**: `var i ↦ 2i`, `op f ts ↦ 2 ⟨f, ⌜ts⌝⟩ + 1`. -/
def giCodeTm : Tm → Nat
  | .var i => 2 * i
  | .op f ts => 2 * giPair f (giCodeL ts) + 1
/-- The code of a list of terms: `[] ↦ 0`, `t :: ts ↦ ⟨⌜t⌝, ⌜ts⌝⟩`. -/
def giCodeL : List Tm → Nat
  | [] => 0
  | t :: ts => giPair (giCodeTm t) (giCodeL ts)
end

mutual
/-- **The coding of terms is injective.** -/
theorem giCodeTm_inj : ∀ (s t : Tm), giCodeTm s = giCodeTm t → s = t
  | .var i, .var j, h => by
    simp only [giCodeTm] at h
    exact congrArg Tm.var (by omega)
  | .var i, .op g us, h => by
    simp only [giCodeTm] at h
    omega
  | .op f ts, .var j, h => by
    simp only [giCodeTm] at h
    omega
  | .op f ts, .op g us, h => by
    simp only [giCodeTm] at h
    obtain ⟨h1, h2⟩ := giPair_inj f (giCodeL ts) g (giCodeL us) (by omega)
    rw [h1, giCodeL_inj ts us h2]
theorem giCodeL_inj : ∀ (ss ts : List Tm), giCodeL ss = giCodeL ts → ss = ts
  | [], [], _ => rfl
  | [], t :: ts, h => by
    simp only [giCodeL] at h
    have := giPair_pos (giCodeTm t) (giCodeL ts)
    omega
  | s :: ss, [], h => by
    simp only [giCodeL] at h
    have := giPair_pos (giCodeTm s) (giCodeL ss)
    omega
  | s :: ss, t :: ts, h => by
    simp only [giCodeL] at h
    obtain ⟨h1, h2⟩ := giPair_inj _ _ _ _ h
    rw [giCodeTm_inj s t h1, giCodeL_inj ss ts h2]
end

/-- The code of a list, given the codes of its entries. -/
def giCodeList {α : Type} (c : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => giPair (c x) (giCodeList c xs)

theorem giCodeList_inj {α : Type} {c : α → Nat} (hc : ∀ x y, c x = c y → x = y) :
    ∀ (xs ys : List α), giCodeList c xs = giCodeList c ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    simp only [giCodeList] at h
    have := giPair_pos (c y) (giCodeList c ys)
    omega
  | x :: xs, [], h => by
    simp only [giCodeList] at h
    have := giPair_pos (c x) (giCodeList c xs)
    omega
  | x :: xs, y :: ys, h => by
    simp only [giCodeList] at h
    obtain ⟨h1, h2⟩ := giPair_inj _ _ _ _ h
    rw [hc x y h1, giCodeList_inj hc xs ys h2]

/-- The code of a sort `S(ts)`: `⟨S, ⌜ts⌝⟩`. -/
def giCodeSrt (A : Srt) : Nat := giPair A.sym (giCodeL A.args)

theorem giCodeSrt_inj (A B : Srt) (h : giCodeSrt A = giCodeSrt B) : A = B := by
  obtain ⟨h1, h2⟩ := giPair_inj _ _ _ _ h
  cases A
  cases B
  simp only at h1 h2
  rw [h1, giCodeL_inj _ _ h2]

/-- The code of a context: the list of the codes of its sorts. -/
def giCodeCtx (Γ : Ctx) : Nat := giCodeList giCodeSrt Γ

theorem giCodeCtx_inj (Γ Δ : Ctx) (h : giCodeCtx Γ = giCodeCtx Δ) : Γ = Δ :=
  giCodeList_inj giCodeSrt_inj Γ Δ h

/-- The code of a declaration: a tag and its parts. -/
def giCodeDecl : Decl → Nat
  | .sort Δ => giPair 0 (giCodeCtx Δ)
  | .op Δ B => giPair 1 (giPair (giCodeCtx Δ) (giCodeSrt B))
  | .ax Δ l r A => giPair 2 (giPair (giCodeCtx Δ) (giPair (giCodeTm l) (giPair (giCodeTm r) (giCodeSrt A))))
  | .sortAx Δ A B => giPair 3 (giPair (giCodeCtx Δ) (giPair (giCodeSrt A) (giCodeSrt B)))

theorem giCodeDecl_inj (D E : Decl) (h : giCodeDecl D = giCodeDecl E) : D = E := by
  cases D <;> cases E <;> simp only [giCodeDecl] at h <;>
    obtain ⟨h1, h2⟩ := giPair_inj _ _ _ _ h <;> simp only [Nat.reduceEqDiff] at h1
  · rw [giCodeCtx_inj _ _ h2]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    rw [giCodeCtx_inj _ _ h3, giCodeSrt_inj _ _ h4]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    obtain ⟨h5, h6⟩ := giPair_inj _ _ _ _ h4
    obtain ⟨h7, h8⟩ := giPair_inj _ _ _ _ h6
    rw [giCodeCtx_inj _ _ h3, giCodeTm_inj _ _ h5, giCodeTm_inj _ _ h7, giCodeSrt_inj _ _ h8]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    obtain ⟨h5, h6⟩ := giPair_inj _ _ _ _ h4
    rw [giCodeCtx_inj _ _ h3, giCodeSrt_inj _ _ h5, giCodeSrt_inj _ _ h6]

/-- The code of a presentation: the list of the codes of its declarations. -/
def giCodePres (P : Pres) : Nat := giCodeList giCodeDecl P

theorem giCodePres_inj (P Q : Pres) (h : giCodePres P = giCodePres Q) : P = Q :=
  giCodeList_inj giCodeDecl_inj P Q h

/-- The code of a judgement: a tag and its parts. -/
def giCodeJ : Judgement → Nat
  | .tele Γ Δ => giPair 0 (giPair (giCodeCtx Γ) (giCodeCtx Δ))
  | .sort Γ A => giPair 1 (giPair (giCodeCtx Γ) (giCodeSrt A))
  | .tm Γ t A => giPair 2 (giPair (giCodeCtx Γ) (giPair (giCodeTm t) (giCodeSrt A)))
  | .tmEq Γ t u A =>
    giPair 3 (giPair (giCodeCtx Γ) (giPair (giCodeTm t) (giPair (giCodeTm u) (giCodeSrt A))))
  | .sortEq Γ A B => giPair 4 (giPair (giCodeCtx Γ) (giPair (giCodeSrt A) (giCodeSrt B)))
  | .args Γ σ ts Δ =>
    giPair 5 (giPair (giCodeCtx Γ) (giPair (giCodeL σ) (giPair (giCodeL ts) (giCodeCtx Δ))))
  | .argsEq Γ σ ss ts Δ =>
    giPair 6 (giPair (giCodeCtx Γ) (giPair (giCodeL σ) (giPair (giCodeL ss)
      (giPair (giCodeL ts) (giCodeCtx Δ)))))

theorem giCodeJ_inj (J K : Judgement) (h : giCodeJ J = giCodeJ K) : J = K := by
  cases J <;> cases K <;> simp only [giCodeJ] at h <;>
    obtain ⟨h1, h2⟩ := giPair_inj _ _ _ _ h <;> simp only [Nat.reduceEqDiff] at h1
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    rw [giCodeCtx_inj _ _ h3, giCodeCtx_inj _ _ h4]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    rw [giCodeCtx_inj _ _ h3, giCodeSrt_inj _ _ h4]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    obtain ⟨h5, h6⟩ := giPair_inj _ _ _ _ h4
    rw [giCodeCtx_inj _ _ h3, giCodeTm_inj _ _ h5, giCodeSrt_inj _ _ h6]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    obtain ⟨h5, h6⟩ := giPair_inj _ _ _ _ h4
    obtain ⟨h7, h8⟩ := giPair_inj _ _ _ _ h6
    rw [giCodeCtx_inj _ _ h3, giCodeTm_inj _ _ h5, giCodeTm_inj _ _ h7, giCodeSrt_inj _ _ h8]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    obtain ⟨h5, h6⟩ := giPair_inj _ _ _ _ h4
    rw [giCodeCtx_inj _ _ h3, giCodeSrt_inj _ _ h5, giCodeSrt_inj _ _ h6]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    obtain ⟨h5, h6⟩ := giPair_inj _ _ _ _ h4
    obtain ⟨h7, h8⟩ := giPair_inj _ _ _ _ h6
    rw [giCodeCtx_inj _ _ h3, giCodeL_inj _ _ h5, giCodeL_inj _ _ h7, giCodeCtx_inj _ _ h8]
  · obtain ⟨h3, h4⟩ := giPair_inj _ _ _ _ h2
    obtain ⟨h5, h6⟩ := giPair_inj _ _ _ _ h4
    obtain ⟨h7, h8⟩ := giPair_inj _ _ _ _ h6
    obtain ⟨h9, h10⟩ := giPair_inj _ _ _ _ h8
    rw [giCodeCtx_inj _ _ h3, giCodeL_inj _ _ h5, giCodeL_inj _ _ h7, giCodeL_inj _ _ h9,
      giCodeCtx_inj _ _ h10]

/-! ## Decoding terms -/

/-- `⟨a, b⟩ ↦ (a, b)`, by halving while even; the fuel bounds `a`. -/
def giUnpair : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | fuel + 1, n => if n % 2 = 1 then (0, n / 2) else
      ((giUnpair fuel (n / 2)).1 + 1, (giUnpair fuel (n / 2)).2)

theorem giUnpair_pair : ∀ (a b fuel : Nat), a < fuel → giUnpair fuel (giPair a b) = (a, b)
  | 0, b, fuel + 1, _ => by
    rw [giPair_zero]
    simp only [giUnpair]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show (2 * b + 1) % 2 = 1 by omega))]
    exact Prod.ext rfl (by omega)
  | a + 1, b, fuel + 1, h => by
    rw [giPair_succ]
    simp only [giUnpair]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (2 * giPair a b % 2 = 1) by omega)),
      show 2 * giPair a b / 2 = giPair a b by omega, giUnpair_pair a b fuel (by omega)]

/-- `giUnpair` with the pair itself as fuel. -/
def giUnpairF (n : Nat) : Nat × Nat := giUnpair n n

theorem giUnpairF_pair (a b : Nat) : giUnpairF (giPair a b) = (a, b) :=
  giUnpair_pair a b _ (giPair_lt_left a b)

mutual
/-- Decode a term, with fuel. -/
def giDecTm : Nat → Nat → Option Tm
  | 0, _ => none
  | d + 1, c =>
    if c % 2 = 0 then some (.var (c / 2)) else
      (giDecL d (giUnpairF (c / 2)).2).map (Tm.op (giUnpairF (c / 2)).1)
/-- Decode a list of terms, with fuel. -/
def giDecL : Nat → Nat → Option (List Tm)
  | 0, _ => none
  | d + 1, c =>
    if c = 0 then some [] else
      match giDecTm d (giUnpairF c).1, giDecL d (giUnpairF c).2 with
      | some x, some xs => some (x :: xs)
      | _, _ => none
end

mutual
/-- **Decoding inverts the coding**, with any fuel above the code. -/
theorem giDecTm_code : ∀ (t : Tm) (d : Nat), giCodeTm t < d → giDecTm d (giCodeTm t) = some t
  | .var i, d + 1, _ => by
    simp only [giDecTm]
    rw [show giCodeTm (.var i) = 2 * i from rfl,
      ite_eq_left_of_eq_true _ _ (eq_true (show 2 * i % 2 = 0 by omega)), show 2 * i / 2 = i by omega]
  | .op f ts, d + 1, h => by
    simp only [giCodeTm] at h
    have hl := giPair_lt_right f (giCodeL ts)
    simp only [giDecTm]
    rw [show giCodeTm (.op f ts) = 2 * giPair f (giCodeL ts) + 1 from rfl,
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((2 * giPair f (giCodeL ts) + 1) % 2 = 0) by omega)),
      show (2 * giPair f (giCodeL ts) + 1) / 2 = giPair f (giCodeL ts) by omega,
      giUnpairF_pair, giDecL_code ts d (by omega)]
    rfl
theorem giDecL_code : ∀ (ts : List Tm) (d : Nat), giCodeL ts < d → giDecL d (giCodeL ts) = some ts
  | [], d + 1, _ => by
    simp [giCodeL, giDecL]
  | t :: ts, d + 1, h => by
    simp only [giCodeL] at h
    have h1 := giPair_lt_left (giCodeTm t) (giCodeL ts)
    have h2 := giPair_lt_right (giCodeTm t) (giCodeL ts)
    have h3 := giPair_pos (giCodeTm t) (giCodeL ts)
    simp only [giDecL]
    rw [show giCodeL (t :: ts) = giPair (giCodeTm t) (giCodeL ts) from rfl,
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (giPair (giCodeTm t) (giCodeL ts) = 0) by omega)),
      giUnpairF_pair, giDecTm_code t d (by omega), giDecL_code ts d (by omega)]
end

end Gat
end TreeCalculus

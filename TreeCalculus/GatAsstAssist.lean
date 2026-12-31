/-
# The assistant: decide what the normalizer covers, search for the rest

`gjAssist pool n k J` takes any judgement `J` of `TT.pres` and answers with a
verdict (`GjVerdict`): a derivation accepted by `check`, a proof that `J` is
not derivable, or no answer.

1. **Recognize.** If `J` is an equation `⊢ l = r : S` whose sort and sides are
   translations of the simply typed fragment, `S = ⟦A⟧` over `⟦Γ⟧`,
   `l = ⟦t⟧`, `r = ⟦u⟧`, the recognizer finds `Γ`, `A`, `t`, `u`
   (`gjRecog`: a decoder from terms of `TT.pres` back to the fragment, whose
   output is checked by re-translating, so it is never trusted).
2. **Decide.** On a recognized equation, `gjDecideV` of `GatAsstDecide`:
   normal forms with a certificate, or a refutation in the set model.
3. **Search.** If the judgement is not recognized, or the decision has no
   answer, the budgeted search of `GatSearch` runs (`gsSearchWith`, with pool
   `pool`, fuel `n` and equational budget `k`), which only returns derivations
   that `check` accepts. That search is exactly what the tree `gsSearchT`
   computes (`gsSearchT_spec`): `gjSearchV_tree` states that the search
   stage's answer is the tree's output.

**What is proved.**
* Soundness: every answer is correct (`gjAssist_correct`): a derivation is
  accepted by `check`, a refutation is a proof of non-derivability.
* Completeness of the decision stage: a fragment equation whose normal forms
  agree is proved (`gjAssistFrag_proved`, for the fragment-level entry point
  `gjAssistFrag`, which takes `t` and `u` directly).
* Completeness of the search stage, where the search is complete: if `J` has a
  derivation within the fuel and equational budget whose data lie in the pool,
  the assistant proves `J` (`gjAssist_complete`), whatever the decision stage
  did (it cannot refute a derivable judgement).

* `gjDecTy`, `gjDecCx`, `gjDecVar`, `gjDecTm`, `gjDecTyAnn`   the decoder (untrusted)
* `GjFrag`, `gjFragJ`, **`gjRecog`**   recognition, checked by re-translation (its answer
                                  carries the proof that it is the judgement)
* `gjSearchV`, **`gjSearchV_tree`**   the search stage, and the tree that computes it
* **`gjAssistFrag`**, **`gjAssist`**, **`gjAssist_correct`**, **`gjAssistFrag_proved`**,
  **`gjAssist_complete`**

Not proved here. That the recognizer recognizes every translated equation
(it is checked on examples in `GatAsstDemo`; a judgement it misses goes to the
search, so this affects completeness, not soundness). The assistant as one
tree: the search stage is the tree `gsSearchT`, but the recognizer, the
normalizer and the certificates are Lean functions, not compiled (see
`GatAsstProg` for the normalizer's core as a tree). Completeness of the
assistant beyond its two stages: an equation that the normalizer does not
prove, the set model does not refute and the budgets do not reach gets no
answer.
-/
import TreeCalculus.GatAsstDecide
import TreeCalculus.GatSearchRun

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## Decoding terms of `TT.pres` back into the fragment -/

/-- A closed type of the translation, `Bool`, `Π a b[ε]` or `Σ a b[ε]` over `◇`. -/
def gjDecTy : Nat → Tm → Option GnTy
  | 0, _ => none
  | _ + 1, .op 48 _ => some .bool
  | n + 1, .op 26 [_, a, .op 9 [_, _, b, _]] => do
    let A ← gjDecTy n a
    let B ← gjDecTy n b
    pure (.arr A B)
  | n + 1, .op 39 [_, a, .op 9 [_, _, b, _]] => do
    let A ← gjDecTy n a
    let B ← gjDecTy n b
    pure (.prod A B)
  | _, _ => none

/-- A type annotation `a₀[ε]` of the translation. -/
def gjDecTyAnn (n : Nat) : Tm → Option GnTy
  | .op 9 [_, _, a, _] => gjDecTy n a
  | _ => none

/-- A translated context `◇.A₁[ε].A₂[ε]…`. -/
def gjDecCx : Nat → Tm → Option (List GnTy)
  | 0, _ => none
  | _ + 1, .op 21 [] => some []
  | n + 1, .op 14 [g, a] => do
    let Γ ← gjDecCx n g
    let A ← gjDecTyAnn n a
    pure (A :: Γ)
  | _, _ => none

/-- A variable, `q` or `x[p]`, of the expected type. -/
def gjDecVar : (Γ : List GnTy) → (A : GnTy) → Tm → Option (GnVar Γ A)
  | [], _, _ => none
  | B :: _, A, .op 16 _ => if h : B = A then (by subst h; exact some .zero) else none
  | _ :: Γ, A, .op 12 [_, _, _, x, .op 15 _] => (gjDecVar Γ A x).map .succ
  | _, _, _ => none

/-- A term of the fragment of the expected type, read off a term of `TT.pres`. -/
def gjDecTm : Nat → (Γ : List GnTy) → (A : GnTy) → Tm → Option (GnTm Γ A)
  | 0, _, _, _ => none
  | n + 1, Γ, A, t =>
    match t with
    | .op 27 [_, _, _, body] =>
      match A with
      | .arr A1 B1 => (gjDecTm n (A1 :: Γ) B1 body).map .lam
      | _ => none
    | .op 37 [_, a, _, f, u] => do
      let A0 ← gjDecTyAnn n a
      let f' ← gjDecTm n Γ (.arr A0 A) f
      let u' ← gjDecTm n Γ A0 u
      pure (.app f' u')
    | .op 40 [_, _, _, x, y] =>
      match A with
      | .prod A1 B1 => do
        let x' ← gjDecTm n Γ A1 x
        let y' ← gjDecTm n Γ B1 y
        pure (.pair x' y')
      | _ => none
    | .op 41 [_, _, b, p] => do
      let B0 ← gjDecTyAnn n b
      let p' ← gjDecTm n Γ (.prod A B0) p
      pure (.fst p')
    | .op 42 [_, a, _, p] => do
      let A0 ← gjDecTyAnn n a
      let p' ← gjDecTm n Γ (.prod A0 A) p
      pure (.snd p')
    | .op 50 _ =>
      match A with
      | .bool => some .tt
      | _ => none
    | .op 51 _ =>
      match A with
      | .bool => some .ff
      | _ => none
    | .op 54 [_, _, x, y, b] => do
      let b' ← gjDecTm n Γ .bool b
      let x' ← gjDecTm n Γ A x
      let y' ← gjDecTm n Γ A y
      pure (.ite b' x' y')
    | _ => (gjDecVar Γ A t).map .var

/-! ## Recognizing equations of the fragment -/

/-- An equation of the fragment: a context, a type, two terms. -/
abbrev GjFrag : Type := (Γ : List GnTy) × (A : GnTy) × GnTm Γ A × GnTm Γ A

/-- Its judgement in `TT.pres`. -/
def gjFragJ (f : GjFrag) : Judgement := gjEqJ f.2.2.1 f.2.2.2

/-- The decoder's fuel. -/
def gjFuel : Nat := 1000

/-- **Recognition**: decode, then check that the translation of the decoded
equation is the judgement. -/
def gjRecog : (J : Judgement) → Option {f : GjFrag // gjFragJ f = J}
  | .tmEq [] l r ⟨3, [g, a]⟩ =>
    match gjDecCx gjFuel g, gjDecTyAnn gjFuel a with
    | some Γ, some A =>
      match gjDecTm gjFuel Γ A l, gjDecTm gjFuel Γ A r with
      | some t, some u =>
        if h : gnTm t = l ∧ gnTm u = r ∧ gnSort Γ A = ⟨3, [g, a]⟩ then
          some ⟨⟨Γ, A, t, u⟩, by
            obtain ⟨h1, h2, h3⟩ := h
            simp only [gjFragJ, gjEqJ, h1, h2, h3]⟩
        else none
      | _, _ => none
    | _, _ => none
  | _ => none

/-! ## The search stage -/

/-- **The search stage**: the budgeted, checked search of `GatSearch`. -/
def gjSearchV (pool : List Tm) (n k : Nat) (J : Judgement) : GjVerdict J :=
  match h : gsSearchWith TT.pres pool J n k with
  | some d => .proved d (gsSearchWith_sound h)
  | none => .unknown

/-- **The search stage is the tree `gsSearchT`**: it proves `J` with `d` exactly when
the tree, run on the code of the search's input, returns the code of `d`. -/
theorem gjSearchV_tree (pool : List Tm) (n k : Nat) (J : Judgement) (d : Deriv) :
    (∃ h, gjSearchV pool n k J = .proved d h) ↔
      Tree.Eval gsSearchT (gsIn TT.pres pool n k J) (gtOpt gtDeriv (some d)) := by
  rw [gsSearchT_spec]
  constructor
  · rintro ⟨_, hv⟩
    unfold gjSearchV at hv
    split at hv
    · next d' hs => cases hv; rw [hs]
    · cases hv
  · intro he
    have hs : gsSearchWith TT.pres pool J n k = some d := by
      cases hs : gsSearchWith TT.pres pool J n k with
      | none => rw [hs] at he; simp [gtOpt] at he
      | some d' =>
        rw [hs] at he
        simp only [gtOpt, Tree.stem.injEq] at he
        rw [gtDeriv_eq.1 he]
    refine ⟨gsSearchWith_sound hs, ?_⟩
    unfold gjSearchV
    split
    · next d' hs' => rw [hs] at hs'; cases hs'; rfl
    · next hs' => rw [hs] at hs'; cases hs'

theorem gjSearchV_proved {pool : List Tm} {n k : Nat} {J : Judgement} {d : Deriv}
    (h : gsSearchWith TT.pres pool J n k = some d) : (gjSearchV pool n k J).isProved = true := by
  unfold gjSearchV
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

/-! ## The assistant -/

/-- **The assistant on an equation of the fragment**: decide; with no answer,
search. -/
def gjAssistFrag (pool : List Tm) (n k : Nat) {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    GjVerdict (gjEqJ t u) :=
  match gjDecideV t u with
  | .unknown => gjSearchV pool n k (gjEqJ t u)
  | v => v

/-- **The assistant on any judgement**: recognize and decide; otherwise, or with no
answer, search. -/
def gjAssist (pool : List Tm) (n k : Nat) (J : Judgement) : GjVerdict J :=
  match gjRecog J with
  | some ⟨⟨_, _, t, u⟩, hJ⟩ =>
    match gjDecideV t u with
    | .proved d hd => .proved d (by rw [← (show gjEqJ t u = J from hJ)]; exact hd)
    | .refuted hr => .refuted (by rw [← (show gjEqJ t u = J from hJ)]; exact hr)
    | .unknown => gjSearchV pool n k J
  | none => gjSearchV pool n k J

/-- **Soundness**: every answer of the assistant is correct. -/
theorem gjAssist_correct (pool : List Tm) (n k : Nat) (J : Judgement) : (gjAssist pool n k J).Correct :=
  GjVerdict.correct _

theorem gjAssistFrag_correct (pool : List Tm) (n k : Nat) {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    (gjAssistFrag pool n k t u).Correct :=
  GjVerdict.correct _

/-- **Equal normal forms: the assistant proves the equation**, by its certificate. -/
theorem gjAssistFrag_proved (pool : List Tm) (n k : Nat) {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : gjNormTm t = gjNormTm u) : (gjAssistFrag pool n k t u).isProved = true := by
  have hp := gjDecideV_proved h
  unfold gjAssistFrag
  rcases hv : gjDecideV t u with ⟨d, hd⟩ | hr | _
  · rfl
  · rw [hv] at hp; cases hp
  · rw [hv] at hp; cases hp

/-- **Completeness where the search is complete**: a judgement with a derivation of
height at most `n`, equational height at most `k` and data in the pool is
proved by the assistant. -/
theorem gjAssist_complete {pool : List Tm} {n k : Nat} {J : Judgement} {d : Deriv}
    (hd : check TT.pres J d = true) (hn : gcHeight d ≤ n) (hk : gsEqH d ≤ k) (hp : gsOK pool d) :
    (gjAssist pool n k J).isProved = true := by
  have hs : (gsSearchWith TT.pres pool J n k).isSome := by
    rw [gsSearchWith_eq]; exact gsFind_complete d J n k hd hn hk hp
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hs
  have hS := gjSearchV_proved hd'
  have hder : Derivable TT.pres J := check_sound _ hd
  unfold gjAssist
  rcases hr : gjRecog J with _ | ⟨⟨Γ, A, t, u⟩, hJ⟩
  · exact hS
  · dsimp only
    rcases hv : gjDecideV t u with ⟨d, hd⟩ | hr' | _
    · rfl
    · rw [← (show gjEqJ t u = J from hJ)] at hder; exact absurd hder hr'
    · exact hS

end Gat
end TreeCalculus

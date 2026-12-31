/-
N3 push, workstream C (part 1): actual GAT presentations of unary
signatures of arbitrary finite size.

The accepted embedding (GatDescent15Gat/Validity/Migration) fixes three
unary symbols. Here the signature is `Fin n` for any `n`, so complete local
alphabets (common and private symbols together) and arbitrary finite word
equation lists become actual `Pres` values:

* `n3pPres n E`: one nullary sort, `n` unary operation declarations, then one
  axiom per equation of `E`; `n3pPres_WF` proves strict-prefix `Pres.WF`.
* `n3pPres_three` identifies the `n = 3` case with the accepted `r15DescPres`.
* `n3pToGat` embeds a native algebra as an actual `SetModel` on `Option X`
  (typed elements `some x`, arbitrary raw fallback); `n3pToGat_isModel`.
* `n3pCode`: a finite coding of an arbitrary signature type by `Fin n`;
  coded presentations and models of native algebras over that signature.
* `n3pMorph σ E`: the actual GAT morphism of a symbol map `σ : Fin n → Fin m`;
  `n3pMorph_WF` proves `gmWF` whenever every mapped source equation is a
  target equation. Model restriction runs from target models to source
  models (contravariance), via the repository's `gmSetModel`.
* `n3pHom_crit`: a typed criterion for `ggSetIsHom` on these presentations.
* `n3pMorph_square`: migrated typed operations are the operations of the
  restricted native algebra. Raw tables on malformed inputs are not compared.

Not proved here: dependent sorts, multi-input operations (see
GatDescentPushBinary), or any execution cost.

Status: source draft, not compiled locally.
-/
import TreeCalculus.GatDescent15Migration

namespace TreeCalculus.Gat

universe u v w

/-! ## Syntax -/

def n3pWord {n : Nat} : List (Fin n) → Tm
  | [] => .var 0
  | o :: os => .op (o.val + 1) [n3pWord os]

abbrev n3pOpDecl : Decl := .op [r15DescSort] r15DescSort

def n3pAx {n : Nat} (e : List (Fin n) × List (Fin n)) : Decl :=
  .ax [r15DescSort] (n3pWord e.1) (n3pWord e.2) r15DescSort

/-- One sort, `n` unary symbols at positions `1..n`, then the axioms. -/
def n3pPres (n : Nat) (E : List (List (Fin n) × List (Fin n))) : Pres :=
  .sort [] :: (List.replicate n n3pOpDecl ++ E.map n3pAx)

theorem n3pWord_three : ∀ os : List (Fin 3), n3pWord os = r15DescWordTm os
  | [] => rfl
  | o :: os => by
    show Tm.op (o.val + 1) [n3pWord os] = Tm.op (o.val + 1) [r15DescWordTm os]
    rw [n3pWord_three os]

/-- The three-symbol instance is exactly the accepted presentation. -/
theorem n3pPres_three (E : List (List (Fin 3) × List (Fin 3))) :
    n3pPres 3 E = r15DescPres E := by
  have hax : E.map n3pAx = E.map r15DescAx := by
    apply List.map_congr_left
    intro q _
    show Decl.ax [r15DescSort] (n3pWord q.1) (n3pWord q.2) r15DescSort =
      Decl.ax [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort
    rw [n3pWord_three, n3pWord_three]
  show Decl.sort [] :: (List.replicate 3 n3pOpDecl ++ E.map n3pAx) = r15DescPres E
  rw [hax]
  all_goals rfl

/-! ## Lookups -/

theorem n3pPres_sort (n : Nat) (E : List (List (Fin n) × List (Fin n))) :
    (n3pPres n E)[0]? = some (.sort []) := rfl

theorem n3pPres_op (n : Nat) (E : List (List (Fin n) × List (Fin n))) (o : Fin n) :
    (n3pPres n E)[o.val + 1]? = some n3pOpDecl := by
  have hlt : o.val < (List.replicate n n3pOpDecl).length := by
    rw [List.length_replicate]; exact o.isLt
  show (List.replicate n n3pOpDecl ++ E.map n3pAx)[o.val]? = some n3pOpDecl
  rw [List.getElem?_append_left hlt, List.getElem?_replicate, ite_eq_left o.isLt]

/-- The axiom for the `j`-th equation sits at position `n + j + 1`. -/
theorem n3pPres_ax (n : Nat) (E : List (List (Fin n) × List (Fin n))) {j : Nat}
    {q : List (Fin n) × List (Fin n)} (hq : E[j]? = some q) :
    (n3pPres n E)[n + j + 1]? = some (n3pAx q) := by
  have hge : (List.replicate n n3pOpDecl).length ≤ n + j := by
    rw [List.length_replicate]; exact Nat.le_add_right n j
  show (List.replicate n n3pOpDecl ++ E.map n3pAx)[n + j]? = some (n3pAx q)
  rw [List.getElem?_append_right hge, List.length_replicate, Nat.add_sub_cancel_left,
    List.getElem?_map, hq]
  all_goals rfl

/-- Every declaration after the sort is an operation or an axiom of `E`. -/
theorem n3pPres_lookup {n : Nat} (E : List (List (Fin n) × List (Fin n))) {k : Nat}
    {D : Decl} (hk : (n3pPres n E)[k + 1]? = some D) :
    (∃ o : Fin n, o.val = k ∧ D = n3pOpDecl) ∨ (n ≤ k ∧ ∃ q, q ∈ E ∧ D = n3pAx q) := by
  have hk' : (List.replicate n n3pOpDecl ++ E.map n3pAx)[k]? = some D := hk
  by_cases hlt : k < n
  · left
    have hlt' : k < (List.replicate n n3pOpDecl).length := by
      rw [List.length_replicate]; exact hlt
    rw [List.getElem?_append_left hlt', List.getElem?_replicate, ite_eq_left hlt,
      Option.some.injEq] at hk'
    exact ⟨⟨k, hlt⟩, rfl, hk'.symm⟩
  · right
    have hge : (List.replicate n n3pOpDecl).length ≤ k := by
      rw [List.length_replicate]; exact Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hk'
    obtain ⟨q, hq, hqD⟩ := List.mem_map.1 (List.mem_of_getElem? hk')
    exact ⟨Nat.le_of_not_lt hlt, q, hq, hqD.symm⟩

/-! ## Typing and validity -/

theorem n3pWord_derivable {n : Nat} {P : Pres} (hs : P[0]? = some (.sort []))
    (hop : ∀ o : Fin n, P[o.val + 1]? = some n3pOpDecl) (os : List (Fin n)) :
    Derivable P (.tm [r15DescSort] (n3pWord os) r15DescSort) := by
  have hΓ := r15DescCtx_derivable hs
  induction os with
  | nil => exact .var hΓ rfl
  | cons o os ih => exact .op (hop o) (.argsCons ih (.argsNil hΓ))

theorem n3pWord_pres (n : Nat) (E : List (List (Fin n) × List (Fin n))) (os : List (Fin n)) :
    Derivable (n3pPres n E) (.tm [r15DescSort] (n3pWord os) r15DescSort) :=
  n3pWord_derivable (n3pPres_sort n E) (n3pPres_op n E) os

theorem n3pAx_valid {n : Nat} {P : Pres} (hs : P[0]? = some (.sort []))
    (hop : ∀ o : Fin n, P[o.val + 1]? = some n3pOpDecl) (q : List (Fin n) × List (Fin n)) :
    (n3pAx q).WF P :=
  ⟨r15DescCtx_derivable hs, r15DescSort_derivable hs (r15DescCtx_derivable hs),
    n3pWord_derivable hs hop q.1, n3pWord_derivable hs hop q.2⟩

theorem n3pPres_prefix_sort (n : Nat) (E : List (List (Fin n) × List (Fin n)))
    {k : Nat} (hk : 0 < k) : ((n3pPres n E).take k)[0]? = some (.sort []) := by
  rw [List.getElem?_take_of_lt hk]
  rfl

theorem n3pPres_prefix_op (n : Nat) (E : List (List (Fin n) × List (Fin n)))
    {k : Nat} (hk : n + 1 ≤ k) (o : Fin n) :
    ((n3pPres n E).take k)[o.val + 1]? = some n3pOpDecl := by
  have hlt : o.val + 1 < k := by have := o.isLt; omega
  rw [List.getElem?_take_of_lt hlt]
  exact n3pPres_op n E o

/-- **Strict-prefix validity** for every size and every finite equation list. -/
theorem n3pPres_WF (n : Nat) (E : List (List (Fin n) × List (Fin n))) : (n3pPres n E).WF := by
  intro k D hk
  rcases k with _ | k
  · simp only [n3pPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact .teleNil
  · rcases n3pPres_lookup E hk with ⟨_, _, rfl⟩ | ⟨hnk, q, _, rfl⟩
    · exact r15DescOp_valid (n3pPres_prefix_sort n E (by omega))
    · exact n3pAx_valid (n3pPres_prefix_sort n E (by omega))
        (n3pPres_prefix_op n E (by omega)) q

theorem n3pPres_scoped (n : Nat) (E : List (List (Fin n) × List (Fin n))) :
    (n3pPres n E).scoped = true :=
  Pres.scoped_of_WF (n3pPres_WF n E)

/-- An equation of `E` is derivable by the actual axiom rule. -/
theorem n3pAx_pres (n : Nat) (E : List (List (Fin n) × List (Fin n)))
    {q : List (Fin n) × List (Fin n)} (hq : q ∈ E) :
    Derivable (n3pPres n E)
      (.tmEq [r15DescSort] (n3pWord q.1) (n3pWord q.2) r15DescSort) := by
  have hm : n3pAx q ∈ n3pPres n E :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
  have hΓ := r15DescCtx_derivable (n3pPres_sort n E)
  have hσ : Derivable (n3pPres n E) (.args [r15DescSort] [.var 0] [.var 0] [r15DescSort]) :=
    .argsCons (.var hΓ rfl) (.argsNil hΓ)
  have h := Derivable.ax hk hσ
  have hsub : ∀ os : List (Fin n), (n3pWord os).subst [.var 0] = n3pWord os := by
    intro os
    have hsc : (n3pWord os).scoped 1 = true := by
      induction os with
      | nil => rfl
      | cons o os ih => simpa only [n3pWord, Tm.scoped, Tm.scopedL, Bool.and_true] using ih
    have := gm_subst_ids (n3pWord os) hsc
    simpa [gmIds] using this
  simpa only [n3pAx, hsub, Srt.subst, r15DescSort, Tm.substL] using h

/-! ## Native algebras as actual GAT models -/

/-- Decoding a GAT operation position to a symbol of `Fin n`. -/
def n3pDec (n : Nat) : Nat → Option (Fin n)
  | 0 => none
  | k + 1 => if h : k < n then some ⟨k, h⟩ else none

theorem n3pDec_succ {n : Nat} (o : Fin n) : n3pDec n (o.val + 1) = some o := by
  obtain ⟨k, hk⟩ := o
  show (if h : k < n then some (⟨k, h⟩ : Fin n) else none) = some ⟨k, hk⟩
  rw [dite_eq_left hk]

/-- Raw application: typed symbol on one typed argument, otherwise fallback. -/
def n3pApp {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X) (k : Nat) :
    Option (Fin n) → List (Option X) → Option X
  | some o, [some x] => some (A.op o x)
  | _, xs => junk k xs

/-- The embedding; `junk` is an explicit arbitrary raw fallback. -/
def n3pToGat {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X) : SetModel (Option X) where
  mem s as x := s = 0 ∧ as = [] ∧ ∃ y, x = some y
  op k xs := n3pApp A junk k (n3pDec n k) xs

theorem n3pToGat_op {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X) (o : Fin n) (x : X) :
    (n3pToGat A junk).op (o.val + 1) [some x] = some (A.op o x) := by
  show n3pApp A junk (o.val + 1) (n3pDec n (o.val + 1)) [some x] = some (A.op o x)
  rw [n3pDec_succ]
  all_goals rfl

theorem n3pToGat_mem {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X) (x : Option X) :
    (n3pToGat A junk).mem 0 [] x ↔ ∃ y, x = some y :=
  ⟨fun h => And.right (And.right h), fun h => ⟨rfl, rfl, h⟩⟩

theorem n3pToGat_word {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X) (os : List (Fin n)) (x : X) :
    (n3pToGat A junk).ev [some x] (n3pWord os) = some (r15DescEval A os x) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change (n3pToGat A junk).op (o.val + 1)
      [(n3pToGat A junk).ev [some x] (n3pWord os)] = _
    rw [ih, n3pToGat_op]
    rfl

/-- Environments of the one-variable context in any model in sets. -/
theorem n3pInCtx {V : Type u} [Inhabited V] (M : SetModel V) (ρ : List V)
    (h : M.inCtx [r15DescSort] ρ) : ∃ x, ρ = [x] ∧ M.mem 0 [] x := by
  cases ρ with
  | nil => simp [SetModel.inCtx, SetModel.argsIn] at h
  | cons x xs =>
    cases xs with
    | cons y ys => simp [SetModel.inCtx, SetModel.argsIn] at h
    | nil => exact ⟨x, rfl, And.left h⟩

theorem n3pToGat_isModel {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X)
    (E : List (List (Fin n) × List (Fin n))) (hA : r15DescHolds A E) :
    (n3pToGat A junk).IsModel (n3pPres n E) := by
  intro k D hk
  rcases k with _ | k
  · simp only [n3pPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    trivial
  · rcases n3pPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨_, q, hq, rfl⟩
    · intro ρ hρ
      obtain ⟨y, rfl, hy⟩ := n3pInCtx _ ρ hρ
      obtain ⟨x, rfl⟩ := (n3pToGat_mem A junk y).1 hy
      exact ⟨rfl, rfl, A.op o x, n3pToGat_op A junk o x⟩
    · intro ρ hρ
      obtain ⟨y, rfl, hy⟩ := n3pInCtx _ ρ hρ
      obtain ⟨x, rfl⟩ := (n3pToGat_mem A junk y).1 hy
      refine ⟨?_, ?_⟩
      · exact ⟨rfl, rfl, r15DescEval A q.1 x, n3pToGat_word A junk q.1 x⟩
      · change (n3pToGat A junk).ev [some x] (n3pWord q.1) =
          (n3pToGat A junk).ev [some x] (n3pWord q.2)
        rw [n3pToGat_word, n3pToGat_word, hA q hq x]

theorem n3pToGat_model {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X)
    (E : List (List (Fin n) × List (Fin n))) (hA : r15DescHolds A E) :
    (n3pToGat A junk).toModel.IsModel (n3pPres n E) :=
  SetModel.toModel_isModel (n3pToGat_isModel A junk E hA)

/-- Conversely, an actual GAT model of this form satisfies the native laws:
typed GAT soundness reflects the equations. -/
theorem n3pToGat_reflect {n : Nat} {X : Type u} (A : r15DescAlg (Fin n) X)
    (junk : Nat → List (Option X) → Option X)
    (E : List (List (Fin n) × List (Fin n)))
    (hM : (n3pToGat A junk).IsModel (n3pPres n E)) : r15DescHolds A E := by
  intro q hq x
  have h := SetModel.gat_sound_of_WF (n3pPres_WF n E) hM (n3pAx_pres n E hq)
  have hx := (h [some x] ⟨⟨rfl, rfl, x, rfl⟩, trivial⟩).2
  rw [n3pToGat_word, n3pToGat_word] at hx
  exact Option.some.inj hx

/-! ## A typed criterion for homomorphisms -/

/-- To prove `ggSetIsHom` for these presentations it suffices to preserve
the typed sort and every unary operation on one typed argument. -/
theorem n3pHom_crit {n : Nat} {V : Type u} {W : Type v} [Inhabited V] [Inhabited W]
    (E : List (List (Fin n) × List (Fin n))) (M : SetModel V) (N : SetModel W) (h : V → W)
    (hsort : ∀ x, M.mem 0 [] x → N.mem 0 [] (h x))
    (hop : ∀ (o : Fin n) x, M.mem 0 [] x → h (M.op (o.val + 1) [x]) = N.op (o.val + 1) [h x]) :
    ggSetIsHom (n3pPres n E) M N h := by
  constructor
  · intro s Δ hs ρ hρ x hx
    rcases s with _ | s
    · simp only [n3pPres, List.getElem?_cons_zero, Option.some.injEq, Decl.sort.injEq] at hs
      subst Δ
      have hnil : ρ = [] := by
        cases ρ <;> simp_all [SetModel.inCtx, SetModel.argsIn]
      subst ρ
      exact hsort x hx
    · exfalso
      rcases n3pPres_lookup E hs with ⟨_, _, hD⟩ | ⟨_, _, _, hD⟩
      · cases hD
      · first
          | cases hD
          | simp [n3pAx] at hD
  · intro k Δ S hk ρ hρ
    rcases k with _ | k
    · simp [n3pPres] at hk
    · rcases n3pPres_lookup E hk with ⟨o, ho, hD⟩ | ⟨_, _, _, hD⟩
      · cases hD
        subst ho
        obtain ⟨x, rfl, hx⟩ := n3pInCtx M ρ hρ
        exact hop o x hx
      · first
          | cases hD
          | simp [n3pAx] at hD

/-- Native homomorphisms are actual GAT homomorphisms, whatever the raw
fallbacks of the two models. -/
theorem n3pToGat_hom {n : Nat} {X : Type u} {Y : Type v}
    {A : r15DescAlg (Fin n) X} {B : r15DescAlg (Fin n) Y} (f : r15DescHom A B)
    (junkA : Nat → List (Option X) → Option X) (junkB : Nat → List (Option Y) → Option Y)
    (E : List (List (Fin n) × List (Fin n))) :
    ggSetIsHom (n3pPres n E) (n3pToGat A junkA) (n3pToGat B junkB) (Option.map f.toFun) := by
  apply n3pHom_crit
  · intro x hx
    obtain ⟨y, rfl⟩ := (n3pToGat_mem A junkA x).1 hx
    exact ⟨rfl, rfl, f.toFun y, rfl⟩
  · intro o x hx
    obtain ⟨y, rfl⟩ := (n3pToGat_mem A junkA x).1 hx
    show Option.map f.toFun ((n3pToGat A junkA).op (o.val + 1) [some y]) =
      (n3pToGat B junkB).op (o.val + 1) [some (f.toFun y)]
    rw [n3pToGat_op, n3pToGat_op]
    exact congrArg some (f.map_op o y)

/-! ## Finite codings of arbitrary signatures -/

/-- A bijective coding of a signature type by `Fin n`. -/
structure n3pCode (S : Type u) (n : Nat) where
  enc : S → Fin n
  dec : Fin n → S
  dec_enc : ∀ s, dec (enc s) = s
  enc_dec : ∀ k, enc (dec k) = k

theorem n3pCode_map_dec_enc {S : Type u} {n : Nat} (c : n3pCode S n) :
    ∀ l : List S, (l.map c.enc).map c.dec = l
  | [] => rfl
  | s :: l => by
    show c.dec (c.enc s) :: (l.map c.enc).map c.dec = s :: l
    rw [c.dec_enc, n3pCode_map_dec_enc c l]

/-- Laws over a coded signature hold in the decoded algebra iff they hold
in the original algebra. -/
theorem n3pCoded_holds {S : Type u} {X : Type v} {n : Nat} (c : n3pCode S n)
    (A : r15DescAlg S X) (E : List (List S × List S)) :
    r15DescHolds (r15DescRestrict c.dec A) (E.map (r15DescMapEq c.enc)) ↔ r15DescHolds A E := by
  constructor
  · intro h p hp x
    have hx := h (r15DescMapEq c.enc p) (List.mem_map.2 ⟨p, hp, rfl⟩) x
    change r15DescEval (r15DescRestrict c.dec A) (p.1.map c.enc) x =
      r15DescEval (r15DescRestrict c.dec A) (p.2.map c.enc) x at hx
    rw [r15DescEval_restrict, r15DescEval_restrict, n3pCode_map_dec_enc,
      n3pCode_map_dec_enc] at hx
    exact hx
  · intro h q hq x
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    change r15DescEval (r15DescRestrict c.dec A) (p.1.map c.enc) x =
      r15DescEval (r15DescRestrict c.dec A) (p.2.map c.enc) x
    rw [r15DescEval_restrict, r15DescEval_restrict, n3pCode_map_dec_enc, n3pCode_map_dec_enc]
    exact h p hp x

/-- The actual presentation of a coded signature with laws `E`. -/
def n3pCodedPres {S : Type u} {n : Nat} (c : n3pCode S n) (E : List (List S × List S)) : Pres :=
  n3pPres n (E.map (r15DescMapEq c.enc))

/-- The actual GAT model of a native algebra over a coded signature. -/
def n3pCodedModel {S : Type u} {X : Type v} {n : Nat} (c : n3pCode S n) (A : r15DescAlg S X)
    (junk : Nat → List (Option X) → Option X) : SetModel (Option X) :=
  n3pToGat (r15DescRestrict c.dec A) junk

theorem n3pCodedModel_isModel {S : Type u} {X : Type v} {n : Nat} (c : n3pCode S n)
    (A : r15DescAlg S X) (junk : Nat → List (Option X) → Option X)
    (E : List (List S × List S)) (hA : r15DescHolds A E) :
    (n3pCodedModel c A junk).IsModel (n3pCodedPres c E) :=
  n3pToGat_isModel _ junk _ ((n3pCoded_holds c A E).2 hA)

/-- Modelhood of the coded presentation is equivalent to the native laws. -/
theorem n3pCodedModel_iff {S : Type u} {X : Type v} {n : Nat} (c : n3pCode S n)
    (A : r15DescAlg S X) (junk : Nat → List (Option X) → Option X)
    (E : List (List S × List S)) :
    (n3pCodedModel c A junk).IsModel (n3pCodedPres c E) ↔ r15DescHolds A E :=
  ⟨fun h => (n3pCoded_holds c A E).1 (n3pToGat_reflect _ junk _ h),
    n3pCodedModel_isModel c A junk E⟩

theorem n3pCodedModel_op {S : Type u} {X : Type v} {n : Nat} (c : n3pCode S n)
    (A : r15DescAlg S X) (junk : Nat → List (Option X) → Option X) (s : S) (x : X) :
    (n3pCodedModel c A junk).op ((c.enc s).val + 1) [some x] = some (A.op s x) := by
  rw [n3pCodedModel, n3pToGat_op]
  show some (A.op (c.dec (c.enc s)) x) = some (A.op s x)
  rw [c.dec_enc]

/-! ## Symbol-map morphisms -/

/-- The actual GAT morphism of a symbol map; axioms have no image. -/
def n3pMorph {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n))) :
    GmMorph :=
  .sort r15DescSort ::
    (List.ofFn (fun o : Fin n => GmImg.op (n3pWord [σ o])) ++ E.map (fun _ => GmImg.none))

theorem n3pMorph_get_op {n m : Nat} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (o : Fin n) :
    (n3pMorph σ E)[o.val + 1]? = some (.op (n3pWord [σ o])) := by
  have hlt : o.val < (List.ofFn (fun o : Fin n => GmImg.op (n3pWord [σ o]))).length := by
    rw [List.length_ofFn]; exact o.isLt
  show (List.ofFn (fun o : Fin n => GmImg.op (n3pWord [σ o])) ++
      E.map (fun _ => GmImg.none))[o.val]? = _
  rw [List.getElem?_append_left hlt, List.getElem?_ofFn, dite_eq_left o.isLt]
  all_goals rfl

theorem n3pMorph_image {n m : Nat} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (o : Fin n) :
    gmOpImg (n3pMorph σ E) (o.val + 1) = n3pWord [σ o] := by
  simp only [gmOpImg, n3pMorph_get_op]

theorem n3pMorph_ctx {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n))) :
    gmCtx (n3pMorph σ E) [r15DescSort] = [r15DescSort] := rfl

theorem n3pMorph_srt {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n))) :
    gmSrt (n3pMorph σ E) r15DescSort = r15DescSort := rfl

/-- The actual executable `gmTm` translation of a word is relabelling. -/
theorem n3pMorph_word {n m : Nat} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (os : List (Fin n)) :
    gmTm (n3pMorph σ E) (n3pWord os) = n3pWord (os.map σ) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [n3pWord, gmTm_op, List.map_cons, List.map_nil, n3pMorph_image]
    simp only [gmInst_op, List.map_cons, List.map_nil, gmInst_var]
    simpa only [List.getD_cons_zero] using
      congrArg (fun t => Tm.op ((σ o).val + 1) [t]) ih

theorem n3pMorph_length {n m : Nat} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) :
    (n3pMorph σ E).length = (n3pPres n E).length := by
  simp [n3pMorph, n3pPres]

theorem n3pShape_of {P : Pres} {F : GmMorph} (hlen : F.length = P.length)
    (h : ∀ (k : Nat) (D : Decl), P[k]? = some D → ∃ I, F[k]? = some I ∧ gmImgKind D I = true) :
    gmShape P F = true := by
  simp only [gmShape, Bool.and_eq_true, beq_iff_eq]
  refine ⟨hlen, ?_⟩
  apply List.all_eq_true.2
  intro k hk
  have hlt := List.mem_range.1 hk
  obtain ⟨D, hD⟩ : ∃ D, P[k]? = some D := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨I, hI, hK⟩ := h k D hD
  simp only [hD, hI, hK]

theorem n3pMorph_shape {n m : Nat} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) :
    gmShape (n3pPres n E) (n3pMorph σ E) = true := by
  apply n3pShape_of (n3pMorph_length σ E)
  intro k D hk
  rcases k with _ | k
  · simp only [n3pPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact ⟨_, rfl, rfl⟩
  · rcases n3pPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨hnk, q, hq, rfl⟩
    · exact ⟨_, n3pMorph_get_op σ E o, rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
      subst hj
      have hjE : j < E.length := by
        have hk' := lt_of_getElem?_some hk
        have hlen : (n3pPres n E).length = n + E.length + 1 := by
          simp [n3pPres] <;> omega
        omega
      have hge : (List.ofFn (fun o : Fin n => GmImg.op (n3pWord [σ o]))).length ≤ n + j := by
        rw [List.length_ofFn]; exact Nat.le_add_right n j
      refine ⟨GmImg.none, ?_, rfl⟩
      show (List.ofFn (fun o : Fin n => GmImg.op (n3pWord [σ o])) ++
        E.map (fun _ => GmImg.none))[n + j]? = some GmImg.none
      rw [List.getElem?_append_right hge, List.length_ofFn, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hjE]
      all_goals rfl

/-- **Morphism validity.** If every mapped source equation is a target
equation, the symbol map is an actual well-formed GAT morphism. -/
theorem n3pMorph_WF {n m : Nat} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (E' : List (List (Fin m) × List (Fin m)))
    (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E') :
    gmWF (n3pPres n E) (n3pPres m E') (n3pMorph σ E) := by
  refine ⟨n3pMorph_shape σ E, ?_⟩
  intro k D hk
  rcases k with _ | k
  · simp only [n3pPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact r15DescSort_derivable (n3pPres_sort m E') .teleNil
  · rcases n3pPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨_, q, hq, rfl⟩
    · show Derivable (n3pPres m E')
        (.tm (gmCtx (n3pMorph σ E) [r15DescSort]) (gmOpImg (n3pMorph σ E) (o.val + 1))
          (gmSrt (n3pMorph σ E) r15DescSort))
      rw [n3pMorph_image]
      exact n3pWord_pres m E' [σ o]
    · have hd := n3pAx_pres m E' (hE q hq)
      show Derivable (n3pPres m E')
        (.tmEq (gmCtx (n3pMorph σ E) [r15DescSort]) (gmTm (n3pMorph σ E) (n3pWord q.1))
          (gmTm (n3pMorph σ E) (n3pWord q.2)) (gmSrt (n3pMorph σ E) r15DescSort))
      rw [n3pMorph_word, n3pMorph_word]
      exact hd

/-- Migrated typed operations are those of the restricted native algebra. -/
theorem n3pMorph_square {n m : Nat} {X : Type u} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (A : r15DescAlg (Fin m) X)
    (junk : Nat → List (Option X) → Option X) (o : Fin n) (x : X) :
    (gmSetModel (n3pMorph σ E) (n3pToGat A junk)).op (o.val + 1) [some x] =
      some (A.op (σ o) x) := by
  change (n3pToGat A junk).toModel.gmEvC [some x] (gmOpImg (n3pMorph σ E) (o.val + 1)) = _
  rw [n3pMorph_image]
  change (n3pToGat A junk).op ((σ o).val + 1) [some x] = _
  rw [n3pToGat_op]

theorem n3pMorph_mem {n m : Nat} {V : Type u} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (N : SetModel V) (x : V) :
    (gmSetModel (n3pMorph σ E) N).mem 0 [] x ↔ N.mem 0 [] x := Iff.rfl

/-- Restriction along a valid symbol map, as an actual GAT model. -/
theorem n3pMorph_model {n m : Nat} {V : Type u} [Inhabited V] (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (E' : List (List (Fin m) × List (Fin m)))
    (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E') {N : SetModel V} (hN : N.IsModel (n3pPres m E')) :
    (gmSetModel (n3pMorph σ E) N).IsModel (n3pPres n E) :=
  gmSet_isModel (n3pPres_scoped m E') (n3pMorph_WF σ E E' hE) hN

/-- The migrated model of an embedded algebra is typed-isomorphic, by the
identity on typed elements, to the embedding of the restricted algebra. -/
theorem n3pMorph_hom_restrict {n m : Nat} {X : Type u} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (A : r15DescAlg (Fin m) X)
    (junk junk' : Nat → List (Option X) → Option X) :
    ggSetIsHom (n3pPres n E) (gmSetModel (n3pMorph σ E) (n3pToGat A junk))
      (n3pToGat (r15DescRestrict σ A) junk') id ∧
    ggSetIsHom (n3pPres n E) (n3pToGat (r15DescRestrict σ A) junk')
      (gmSetModel (n3pMorph σ E) (n3pToGat A junk)) id := by
  constructor
  · apply n3pHom_crit
    · intro x hx; exact hx
    · intro o x hx
      obtain ⟨y, rfl⟩ := (n3pToGat_mem A junk x).1 hx
      show (gmSetModel (n3pMorph σ E) (n3pToGat A junk)).op (o.val + 1) [some y] =
        (n3pToGat (r15DescRestrict σ A) junk').op (o.val + 1) [some y]
      rw [n3pMorph_square, n3pToGat_op]
      all_goals rfl
  · apply n3pHom_crit
    · intro x hx; exact hx
    · intro o x hx
      obtain ⟨y, rfl⟩ := (n3pToGat_mem _ junk' x).1 hx
      show (n3pToGat (r15DescRestrict σ A) junk').op (o.val + 1) [some y] =
        (gmSetModel (n3pMorph σ E) (n3pToGat A junk)).op (o.val + 1) [some y]
      rw [n3pMorph_square, n3pToGat_op]
      all_goals rfl

end TreeCalculus.Gat

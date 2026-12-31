/-
N3 push, workstream D: binary syntax and its actual GAT correspondence.

The accepted `GatDescent15MigrationArity` has native terms with unary and
binary operations over a finite variable context, and native binary gluing.
This module adds:

* simultaneous substitution and renaming of those terms, with
  evaluation-substitution, substitution composition, closure of satisfied
  equations under substitution, and symbol-map translation commuting with
  substitution and evaluation (`n3pBEval_restrict`);
* an actual GAT presentation `n3pBPres nu nb n E`: one sort, `nu` unary and
  `nb` binary operation declarations (argument contexts `[s]` and `[s,s]`),
  and the equations of `E` as axioms in the context of `n` variables;
  strict-prefix `Pres.WF`; typing of every encoded term by `Derivable`;
* the embedding `n3pBToGat` as an actual `SetModel` with evaluation
  correspondence on both arguments, and `IsModel ↔` native laws;
* actual GAT migration along unary/binary symbol maps (`gmWF` from law
  containment) with the typed operation square on two arguments;
* asymmetric, nested controls: a swapped-argument equation is not derivable
  (by soundness against an actual model), the checker accepts the true axiom
  instance and rejects the swapped goal, and native transport through
  negation distinguishes swapped and missing inputs.

Not proved here: dependent sorts, binary family gluing or binary hom-gluing
interfaces, or any execution cost.

Status: source draft, not compiled locally.
-/
import TreeCalculus.GatDescent15MigrationExamples

set_option autoImplicit false

namespace TreeCalculus.Gat

universe u v w x y

/-! ## Substitution, renaming and symbol maps -/

section bsyntax

variable {O : Type u} {B : Type v}

def n3pBSubst {n m : Nat} (σ : Fin n → r15DescBinaryTerm O B m) :
    r15DescBinaryTerm O B n → r15DescBinaryTerm O B m
  | .var i => σ i
  | .unary o t => .unary o (n3pBSubst σ t)
  | .binary b s t => .binary b (n3pBSubst σ s) (n3pBSubst σ t)

def n3pBRename {n m : Nat} (ρ : Fin n → Fin m) : r15DescBinaryTerm O B n → r15DescBinaryTerm O B m :=
  n3pBSubst (fun i => .var (ρ i))

theorem n3pBEval_subst {X : Type w} {n m : Nat} (A : r15DescBinaryAlg O B X) (η : Fin m → X)
    (σ : Fin n → r15DescBinaryTerm O B m) (t : r15DescBinaryTerm O B n) :
    r15DescBinaryEval A η (n3pBSubst σ t) =
      r15DescBinaryEval A (fun i => r15DescBinaryEval A η (σ i)) t := by
  induction t with
  | var i => rfl
  | unary o t ih => simp only [n3pBSubst, r15DescBinaryEval, ih]
  | binary b s t ihs iht => simp only [n3pBSubst, r15DescBinaryEval, ihs, iht]

theorem n3pBEval_rename {X : Type w} {n m : Nat} (A : r15DescBinaryAlg O B X) (η : Fin m → X)
    (ρ : Fin n → Fin m) (t : r15DescBinaryTerm O B n) :
    r15DescBinaryEval A η (n3pBRename ρ t) = r15DescBinaryEval A (fun i => η (ρ i)) t :=
  n3pBEval_subst A η _ t

theorem n3pBSubst_subst {n m k : Nat} (σ : Fin n → r15DescBinaryTerm O B m)
    (τ : Fin m → r15DescBinaryTerm O B k) (t : r15DescBinaryTerm O B n) :
    n3pBSubst τ (n3pBSubst σ t) = n3pBSubst (fun i => n3pBSubst τ (σ i)) t := by
  induction t with
  | var i => rfl
  | unary o t ih => simp only [n3pBSubst, ih]
  | binary b s t ihs iht => simp only [n3pBSubst, ihs, iht]

theorem n3pBSubst_var {n : Nat} (t : r15DescBinaryTerm O B n) :
    n3pBSubst (fun i => .var i) t = t := by
  induction t with
  | var i => rfl
  | unary o t ih => simp only [n3pBSubst, ih]
  | binary b s t ihs iht => simp only [n3pBSubst, ihs, iht]

/-- Satisfied equations are closed under arbitrary substitution. -/
theorem n3pBHolds_subst {X : Type w} {n m : Nat} (A : r15DescBinaryAlg O B X)
    (E : List (r15DescBinaryTerm O B n × r15DescBinaryTerm O B n))
    (h : r15DescBinaryHolds A E) (σ : Fin n → r15DescBinaryTerm O B m) :
    r15DescBinaryHolds A (E.map (fun q => (n3pBSubst σ q.1, n3pBSubst σ q.2))) := by
  intro q hq η
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  show r15DescBinaryEval A η (n3pBSubst σ p.1) = r15DescBinaryEval A η (n3pBSubst σ p.2)
  rw [n3pBEval_subst, n3pBEval_subst]
  exact h p hp _

/-- Transport along a binary isomorphism commutes with substitution. -/
theorem n3pBIso_subst {X : Type w} {Y : Type x} {n m : Nat}
    {A : r15DescBinaryAlg O B X} {C : r15DescBinaryAlg O B Y} (e : r15DescBinaryIso A C)
    (η : Fin m → X) (σ : Fin n → r15DescBinaryTerm O B m) (t : r15DescBinaryTerm O B n) :
    e.unaryIso.toFun (r15DescBinaryEval A η (n3pBSubst σ t)) =
      r15DescBinaryEval C (fun i => e.unaryIso.toFun (η i)) (n3pBSubst σ t) :=
  r15DescBinaryIso_eval e η _

variable {O' : Type x} {B' : Type y}

/-- Translation of terms along unary and binary symbol maps. -/
def n3pBMap (fu : O → O') (fb : B → B') {n : Nat} :
    r15DescBinaryTerm O B n → r15DescBinaryTerm O' B' n
  | .var i => .var i
  | .unary o t => .unary (fu o) (n3pBMap fu fb t)
  | .binary b s t => .binary (fb b) (n3pBMap fu fb s) (n3pBMap fu fb t)

/-- Restriction of a binary algebra along symbol maps (contravariant). -/
def n3pBRestrict {X : Type w} (fu : O → O') (fb : B → B') (A : r15DescBinaryAlg O' B' X) :
    r15DescBinaryAlg O B X :=
  ⟨r15DescRestrict fu A.unary, fun b => A.binary (fb b)⟩

theorem n3pBEval_restrict {X : Type w} {n : Nat} (fu : O → O') (fb : B → B')
    (A : r15DescBinaryAlg O' B' X) (η : Fin n → X) (t : r15DescBinaryTerm O B n) :
    r15DescBinaryEval (n3pBRestrict fu fb A) η t = r15DescBinaryEval A η (n3pBMap fu fb t) := by
  induction t with
  | var i => rfl
  | unary o t ih =>
    show A.unary.op (fu o) (r15DescBinaryEval (n3pBRestrict fu fb A) η t) =
      A.unary.op (fu o) (r15DescBinaryEval A η (n3pBMap fu fb t))
    rw [ih]
  | binary b s t ihs iht =>
    show A.binary (fb b) (r15DescBinaryEval (n3pBRestrict fu fb A) η s)
        (r15DescBinaryEval (n3pBRestrict fu fb A) η t) =
      A.binary (fb b) (r15DescBinaryEval A η (n3pBMap fu fb s))
        (r15DescBinaryEval A η (n3pBMap fu fb t))
    rw [ihs, iht]

theorem n3pBMap_subst (fu : O → O') (fb : B → B') {n m : Nat}
    (σ : Fin n → r15DescBinaryTerm O B m) (t : r15DescBinaryTerm O B n) :
    n3pBMap fu fb (n3pBSubst σ t) = n3pBSubst (fun i => n3pBMap fu fb (σ i)) (n3pBMap fu fb t) := by
  induction t with
  | var i => rfl
  | unary o t ih => simp only [n3pBSubst, n3pBMap, ih]
  | binary b s t ihs iht => simp only [n3pBSubst, n3pBMap, ihs, iht]

/-- Satisfaction commutes with symbol translation, including noninjective maps. -/
theorem n3pBHolds_restrict {X : Type w} {n : Nat} (fu : O → O') (fb : B → B')
    (A : r15DescBinaryAlg O' B' X) (E : List (r15DescBinaryTerm O B n × r15DescBinaryTerm O B n)) :
    r15DescBinaryHolds (n3pBRestrict fu fb A) E ↔
      r15DescBinaryHolds A (E.map (fun q => (n3pBMap fu fb q.1, n3pBMap fu fb q.2))) := by
  constructor
  · intro h q hq η
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    show r15DescBinaryEval A η (n3pBMap fu fb p.1) = r15DescBinaryEval A η (n3pBMap fu fb p.2)
    rw [← n3pBEval_restrict, ← n3pBEval_restrict]
    exact h p hp η
  · intro h p hp η
    rw [n3pBEval_restrict, n3pBEval_restrict]
    exact h _ (List.mem_map.2 ⟨p, hp, rfl⟩) η

end bsyntax

/-! ## The actual binary GAT presentation -/

/-- The context of `n` variables of the one sort. -/
def n3pBCtx (n : Nat) : Ctx := List.replicate n r15DescSort

abbrev n3pBUDecl : Decl := .op [r15DescSort] r15DescSort
abbrev n3pBBDecl : Decl := .op [r15DescSort, r15DescSort] r15DescSort

/-- Unary symbol `o` sits at `o+1`, binary symbol `b` at `nu+b+1`. -/
def n3pBEnc {nu nb n : Nat} : r15DescBinaryTerm (Fin nu) (Fin nb) n → Tm
  | .var i => .var i.val
  | .unary o t => .op (o.val + 1) [n3pBEnc t]
  | .binary b s t => .op (nu + b.val + 1) [n3pBEnc s, n3pBEnc t]

def n3pBAx {nu nb n : Nat}
    (q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n) : Decl :=
  .ax (n3pBCtx n) (n3pBEnc q.1) (n3pBEnc q.2) r15DescSort

def n3pBPres (nu nb n : Nat)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    Pres :=
  .sort [] :: (List.replicate nu n3pBUDecl ++ (List.replicate nb n3pBBDecl ++ E.map n3pBAx))

section pres

variable {nu nb n : Nat}

theorem n3pBPres_sort
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    (n3pBPres nu nb n E)[0]? = some (.sort []) := rfl

theorem n3pBPres_un
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (o : Fin nu) : (n3pBPres nu nb n E)[o.val + 1]? = some n3pBUDecl := by
  have hlt : o.val < (List.replicate nu n3pBUDecl).length := by
    rw [List.length_replicate]; exact o.isLt
  show (List.replicate nu n3pBUDecl ++
    (List.replicate nb n3pBBDecl ++ E.map n3pBAx))[o.val]? = some n3pBUDecl
  rw [List.getElem?_append_left hlt, List.getElem?_replicate, ite_eq_left o.isLt]

theorem n3pBPres_bin
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (b : Fin nb) : (n3pBPres nu nb n E)[nu + b.val + 1]? = some n3pBBDecl := by
  have hge : (List.replicate nu n3pBUDecl).length ≤ nu + b.val := by
    rw [List.length_replicate]; exact Nat.le_add_right nu b.val
  have hlt : b.val < (List.replicate nb n3pBBDecl).length := by
    rw [List.length_replicate]; exact b.isLt
  show (List.replicate nu n3pBUDecl ++
    (List.replicate nb n3pBBDecl ++ E.map n3pBAx))[nu + b.val]? = some n3pBBDecl
  rw [List.getElem?_append_right hge, List.length_replicate, Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt, List.getElem?_replicate, ite_eq_left b.isLt]

/-- Every declaration after the sort is a unary symbol, a binary symbol or
an axiom of `E`. -/
theorem n3pBPres_lookup
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {k : Nat} {D : Decl} (hk : (n3pBPres nu nb n E)[k + 1]? = some D) :
    (∃ o : Fin nu, o.val = k ∧ D = n3pBUDecl) ∨ (∃ b : Fin nb, nu + b.val = k ∧ D = n3pBBDecl) ∨
      (nu + nb ≤ k ∧ ∃ q, q ∈ E ∧ D = n3pBAx q) := by
  have hk' : (List.replicate nu n3pBUDecl ++
      (List.replicate nb n3pBBDecl ++ E.map n3pBAx))[k]? = some D := hk
  by_cases h1 : k < nu
  · left
    have hlt : k < (List.replicate nu n3pBUDecl).length := by
      rw [List.length_replicate]; exact h1
    rw [List.getElem?_append_left hlt, List.getElem?_replicate, ite_eq_left h1,
      Option.some.injEq] at hk'
    exact ⟨⟨k, h1⟩, rfl, hk'.symm⟩
  · right
    have hge : (List.replicate nu n3pBUDecl).length ≤ k := by
      rw [List.length_replicate]; exact Nat.le_of_not_lt h1
    rw [List.getElem?_append_right hge, List.length_replicate] at hk'
    by_cases h2 : k - nu < nb
    · left
      have hlt : k - nu < (List.replicate nb n3pBBDecl).length := by
        rw [List.length_replicate]; exact h2
      rw [List.getElem?_append_left hlt, List.getElem?_replicate, ite_eq_left h2,
        Option.some.injEq] at hk'
      exact ⟨⟨k - nu, h2⟩, by show nu + (k - nu) = k; omega, hk'.symm⟩
    · right
      have hge' : (List.replicate nb n3pBBDecl).length ≤ k - nu := by
        rw [List.length_replicate]; exact Nat.le_of_not_lt h2
      rw [List.getElem?_append_right hge'] at hk'
      obtain ⟨q, hq, hqD⟩ := List.mem_map.1 (List.mem_of_getElem? hk')
      exact ⟨by omega, q, hq, hqD.symm⟩

end pres

/-! ## Typing and validity -/

/-- Telescopes grow at the end (as in `GatHoldsWF.gw_tele_snoc`). -/
theorem n3pTele_snoc {P : Pres} : ∀ {Γ Δ : Ctx} {A : Srt}, Derivable P (.tele Γ Δ) →
    Derivable P (.sort (Γ ++ Δ) A) → Derivable P (.tele Γ (Δ ++ [A]))
  | Γ, [], A, _, hA => by
    rw [List.append_nil] at hA
    show Derivable P (.tele Γ [A])
    exact .teleCons hA .teleNil
  | Γ, B :: Δ, A, h, hA => by
    cases h with
    | teleCons hB hΔ =>
      have hA' : Derivable P (.sort ((Γ ++ [B]) ++ Δ) A) := by
        rw [List.append_assoc]
        exact hA
      show Derivable P (.tele Γ (B :: (Δ ++ [A])))
      exact .teleCons hB (n3pTele_snoc hΔ hA')

theorem n3pBCtx_derivable {P : Pres} (hs : P[0]? = some (.sort [])) :
    ∀ n, Derivable P (.ctx (n3pBCtx n))
  | 0 => .teleNil
  | n + 1 => by
    have ih := n3pBCtx_derivable hs n
    have h := n3pTele_snoc (Γ := []) ih (r15DescSort_derivable hs ih)
    have heq : n3pBCtx (n + 1) = n3pBCtx n ++ [r15DescSort] := List.replicate_succ'
    rw [heq]
    exact h

theorem n3pBCtx_get {n : Nat} {j : Nat} (hj : j < n) : (n3pBCtx n)[j]? = some r15DescSort := by
  unfold n3pBCtx
  rw [List.getElem?_replicate, ite_eq_left hj]

theorem n3pBEnc_derivable {nu nb n : Nat} {P : Pres} (hs : P[0]? = some (.sort []))
    (hu : ∀ o : Fin nu, P[o.val + 1]? = some n3pBUDecl)
    (hb : ∀ b : Fin nb, P[nu + b.val + 1]? = some n3pBBDecl)
    (t : r15DescBinaryTerm (Fin nu) (Fin nb) n) :
    Derivable P (.tm (n3pBCtx n) (n3pBEnc t) r15DescSort) := by
  have hΓ := n3pBCtx_derivable hs n
  induction t with
  | var i => exact .var hΓ (n3pBCtx_get i.isLt)
  | unary o t ih => exact .op (hu o) (.argsCons ih (.argsNil hΓ))
  | binary c s t ihs iht => exact .op (hb c) (.argsCons ihs (.argsCons iht (.argsNil hΓ)))

theorem n3pBPres_prefix_sort {nu nb n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {k : Nat} (hk : 0 < k) : ((n3pBPres nu nb n E).take k)[0]? = some (.sort []) := by
  rw [List.getElem?_take_of_lt hk]
  rfl

theorem n3pBPres_prefix_un {nu nb n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {k : Nat} (hk : nu + nb + 1 ≤ k) (o : Fin nu) :
    ((n3pBPres nu nb n E).take k)[o.val + 1]? = some n3pBUDecl := by
  have hlt : o.val + 1 < k := by have := o.isLt; omega
  rw [List.getElem?_take_of_lt hlt]
  exact n3pBPres_un E o

theorem n3pBPres_prefix_bin {nu nb n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {k : Nat} (hk : nu + nb + 1 ≤ k) (b : Fin nb) :
    ((n3pBPres nu nb n E).take k)[nu + b.val + 1]? = some n3pBBDecl := by
  have hlt : nu + b.val + 1 < k := by have := b.isLt; omega
  rw [List.getElem?_take_of_lt hlt]
  exact n3pBPres_bin E b

/-- **Strict-prefix validity** of every binary presentation. -/
theorem n3pBPres_WF (nu nb n : Nat)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    (n3pBPres nu nb n E).WF := by
  intro k D hk
  rcases k with _ | k
  · simp only [n3pBPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact .teleNil
  · have hs := n3pBPres_prefix_sort E (k := k + 1) (by omega)
    rcases n3pBPres_lookup E hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hnk, q, _, rfl⟩
    · exact r15DescOp_valid hs
    · exact ⟨n3pBCtx_derivable hs 2, r15DescSort_derivable hs (n3pBCtx_derivable hs 2)⟩
    · exact ⟨n3pBCtx_derivable hs n, r15DescSort_derivable hs (n3pBCtx_derivable hs n),
        n3pBEnc_derivable hs (n3pBPres_prefix_un E (by omega))
          (n3pBPres_prefix_bin E (by omega)) q.1,
        n3pBEnc_derivable hs (n3pBPres_prefix_un E (by omega))
          (n3pBPres_prefix_bin E (by omega)) q.2⟩

theorem n3pBEnc_pres {nu nb n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (t : r15DescBinaryTerm (Fin nu) (Fin nb) n) :
    Derivable (n3pBPres nu nb n E) (.tm (n3pBCtx n) (n3pBEnc t) r15DescSort) :=
  n3pBEnc_derivable (n3pBPres_sort E) (n3pBPres_un E) (n3pBPres_bin E) t

/-! ## Identity substitution and axiom instances -/

theorem n3pBIds_args {P : Pres} {n : Nat} (hΓ : Derivable P (.ctx (n3pBCtx n))) (σ : List Tm) :
    ∀ k j, j + k ≤ n →
      Derivable P (.args (n3pBCtx n) σ ((List.range' j k).map Tm.var)
        (List.replicate k r15DescSort))
  | 0, _, _ => .argsNil hΓ
  | k + 1, j, h =>
    .argsCons (.var hΓ (n3pBCtx_get (by omega)))
      (n3pBIds_args hΓ σ k (j + 1) (by omega))

theorem n3pBEnc_scoped {nu nb n : Nat} (t : r15DescBinaryTerm (Fin nu) (Fin nb) n) :
    (n3pBEnc t).scoped n = true := by
  induction t with
  | var i => simp [n3pBEnc, Tm.scoped, i.isLt]
  | unary o t ih => simpa only [n3pBEnc, Tm.scoped, Tm.scopedL, Bool.and_true] using ih
  | binary c s t ihs iht =>
    simp only [n3pBEnc, Tm.scoped, Tm.scopedL, Bool.and_true, Bool.and_eq_true]
    exact ⟨ihs, iht⟩

/-- An equation of `E` is derivable by the actual axiom rule at the identity
substitution. -/
theorem n3pBAx_pres {nu nb n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n}
    (hq : q ∈ E) :
    Derivable (n3pBPres nu nb n E)
      (.tmEq (n3pBCtx n) (n3pBEnc q.1) (n3pBEnc q.2) r15DescSort) := by
  have hm : n3pBAx q ∈ n3pBPres nu nb n E :=
    List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)))
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
  have hΓ := n3pBCtx_derivable (n3pBPres_sort E) n
  have hσ : Derivable (n3pBPres nu nb n E)
      (.args (n3pBCtx n) (gmIds n) (gmIds n) (n3pBCtx n)) := by
    have h := n3pBIds_args hΓ (gmIds n) n 0 (by omega)
    have h1 : (List.range' 0 n).map Tm.var = gmIds n := by
      rw [gmIds, List.range_eq_range']
    rw [h1] at h
    exact h
  have h := Derivable.ax hk hσ
  have hl := gm_subst_ids (n3pBEnc q.1) (n3pBEnc_scoped q.1)
  have hr := gm_subst_ids (n3pBEnc q.2) (n3pBEnc_scoped q.2)
  simpa only [n3pBAx, hl, hr, Srt.subst, r15DescSort, Tm.substL] using h

/-! ## The embedding as an actual GAT model -/

inductive n3pBSym (nu nb : Nat) where
  | un (o : Fin nu)
  | bin (b : Fin nb)

def n3pBDec (nu nb : Nat) : Nat → Option (n3pBSym nu nb)
  | 0 => none
  | k + 1 =>
    if h : k < nu then some (.un ⟨k, h⟩)
    else if h' : k - nu < nb then some (.bin ⟨k - nu, h'⟩) else none

theorem n3pBDec_un {nu nb : Nat} (o : Fin nu) : n3pBDec nu nb (o.val + 1) = some (.un o) := by
  obtain ⟨k, hk⟩ := o
  show (if h : k < nu then some (n3pBSym.un (nb := nb) ⟨k, h⟩)
    else if h' : k - nu < nb then some (n3pBSym.bin ⟨k - nu, h'⟩) else none) = some (.un ⟨k, hk⟩)
  rw [dite_eq_left hk]

theorem n3pBDec_bin {nu nb : Nat} (b : Fin nb) : n3pBDec nu nb (nu + b.val + 1) = some (.bin b) := by
  obtain ⟨k, hk⟩ := b
  show (if h : nu + k < nu then some (n3pBSym.un (nb := nb) ⟨nu + k, h⟩)
    else if h' : nu + k - nu < nb then some (n3pBSym.bin ⟨nu + k - nu, h'⟩) else none) =
      some (.bin ⟨k, hk⟩)
  have hn : ¬ (nu + k < nu) := by omega
  have h' : nu + k - nu < nb := by omega
  rw [dite_eq_right hn, dite_eq_left h']
  exact congrArg (fun z : Fin nb => some (n3pBSym.bin (nu := nu) z))
    (Fin.eq_of_val_eq (Nat.add_sub_cancel_left nu k))

def n3pBApp {nu nb : Nat} {X : Type u} (A : r15DescBinaryAlg (Fin nu) (Fin nb) X)
    (junk : Nat → List (Option X) → Option X) (k : Nat) :
    Option (n3pBSym nu nb) → List (Option X) → Option X
  | some (.un o), [some x] => some (A.unary.op o x)
  | some (.bin b), [some x, some y] => some (A.binary b x y)
  | _, xs => junk k xs

/-- The embedding; `junk` is an explicit arbitrary raw fallback. -/
def n3pBToGat {nu nb : Nat} {X : Type u} (A : r15DescBinaryAlg (Fin nu) (Fin nb) X)
    (junk : Nat → List (Option X) → Option X) : SetModel (Option X) where
  mem s as x := s = 0 ∧ as = [] ∧ ∃ y, x = some y
  op k xs := n3pBApp A junk k (n3pBDec nu nb k) xs

section model

variable {nu nb : Nat} {X : Type u} (A : r15DescBinaryAlg (Fin nu) (Fin nb) X)
  (junk : Nat → List (Option X) → Option X)

theorem n3pBToGat_un (o : Fin nu) (x : X) :
    (n3pBToGat A junk).op (o.val + 1) [some x] = some (A.unary.op o x) := by
  show n3pBApp A junk (o.val + 1) (n3pBDec nu nb (o.val + 1)) [some x] = _
  rw [n3pBDec_un]
  all_goals rfl

theorem n3pBToGat_bin (b : Fin nb) (x y : X) :
    (n3pBToGat A junk).op (nu + b.val + 1) [some x, some y] = some (A.binary b x y) := by
  show n3pBApp A junk (nu + b.val + 1) (n3pBDec nu nb (nu + b.val + 1)) [some x, some y] = _
  rw [n3pBDec_bin]
  all_goals rfl

/-- Typed environments of `n` variables. -/
def n3pBEnv {n : Nat} (η : Fin n → X) : List (Option X) := List.ofFn (fun i => some (η i))

theorem n3pBEnv_get {n : Nat} (η : Fin n → X) (i : Fin n) :
    (n3pBEnv η).getD i.val default = some (η i) := by
  rw [List.getD_eq_getElem?_getD, n3pBEnv, List.getElem?_ofFn, dite_eq_left i.isLt]
  all_goals rfl

/-- **Evaluation correspondence**, on both arguments of binary symbols. -/
theorem n3pBToGat_ev {n : Nat} (η : Fin n → X) (t : r15DescBinaryTerm (Fin nu) (Fin nb) n) :
    (n3pBToGat A junk).ev (n3pBEnv η) (n3pBEnc t) = some (r15DescBinaryEval A η t) := by
  induction t with
  | var i => exact n3pBEnv_get η i
  | unary o t ih =>
    change (n3pBToGat A junk).op (o.val + 1)
      [(n3pBToGat A junk).ev (n3pBEnv η) (n3pBEnc t)] = _
    rw [ih, n3pBToGat_un]
    rfl
  | binary c s t ihs iht =>
    change (n3pBToGat A junk).op (nu + c.val + 1)
      [(n3pBToGat A junk).ev (n3pBEnv η) (n3pBEnc s),
        (n3pBToGat A junk).ev (n3pBEnv η) (n3pBEnc t)] = _
    rw [ihs, iht, n3pBToGat_bin]
    rfl

theorem n3pBEnv_argsIn (η' : List (Option X)) :
    ∀ (n : Nat) (η : Fin n → X), (n3pBToGat A junk).argsIn (n3pBCtx n) η' (n3pBEnv η)
  | 0, η => by
    unfold n3pBEnv
    rw [List.ofFn_zero]
    trivial
  | n + 1, η => by
    unfold n3pBEnv
    rw [List.ofFn_succ]
    exact ⟨⟨rfl, rfl, η 0, rfl⟩, n3pBEnv_argsIn η' n (fun i => η i.succ)⟩

theorem n3pBArgs_env (η' : List (Option X)) :
    ∀ (n : Nat) (ρ : List (Option X)), (n3pBToGat A junk).argsIn (n3pBCtx n) η' ρ →
      ∃ v : Fin n → X, ρ = n3pBEnv v
  | 0, [], _ => ⟨Fin.elim0, by unfold n3pBEnv; rw [List.ofFn_zero]⟩
  | 0, _ :: _, h => absurd h (by simp [n3pBCtx, SetModel.argsIn])
  | n + 1, [], h => absurd h (by simp [n3pBCtx, List.replicate_succ, SetModel.argsIn])
  | n + 1, z :: zs, h => by
    obtain ⟨hz, hzs⟩ := h
    obtain ⟨y, rfl⟩ := And.right (And.right hz)
    obtain ⟨v, rfl⟩ := n3pBArgs_env η' n zs hzs
    refine ⟨fun i => Fin.cases y v i, ?_⟩
    unfold n3pBEnv
    rw [List.ofFn_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]

theorem n3pBInCtx1 {V : Type v} [Inhabited V] (M : SetModel V) (ρ : List V)
    (h : M.inCtx [r15DescSort] ρ) : ∃ z, ρ = [z] ∧ M.mem 0 [] z := by
  cases ρ with
  | nil => simp [SetModel.inCtx, SetModel.argsIn] at h
  | cons z zs =>
    cases zs with
    | cons _ _ => simp [SetModel.inCtx, SetModel.argsIn] at h
    | nil => exact ⟨z, rfl, And.left h⟩

theorem n3pBInCtx2 {V : Type v} [Inhabited V] (M : SetModel V) (ρ : List V)
    (h : M.inCtx [r15DescSort, r15DescSort] ρ) :
    ∃ z z', ρ = [z, z'] ∧ M.mem 0 [] z ∧ M.mem 0 [] z' := by
  cases ρ with
  | nil => simp [SetModel.inCtx, SetModel.argsIn] at h
  | cons z zs =>
    cases zs with
    | nil => simp [SetModel.inCtx, SetModel.argsIn] at h
    | cons z' zs =>
      cases zs with
      | cons _ _ => simp [SetModel.inCtx, SetModel.argsIn] at h
      | nil => exact ⟨z, z', rfl, And.left h, And.left (And.right h)⟩

theorem n3pBToGat_isModel {n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (hA : r15DescBinaryHolds A E) : (n3pBToGat A junk).IsModel (n3pBPres nu nb n E) := by
  intro k D hk
  rcases k with _ | k
  · simp only [n3pBPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    trivial
  · rcases n3pBPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨_, q, hq, rfl⟩
    · intro ρ hρ
      obtain ⟨z, rfl, hz⟩ := n3pBInCtx1 _ ρ hρ
      obtain ⟨x, rfl⟩ := And.right (And.right hz)
      exact ⟨rfl, rfl, _, n3pBToGat_un A junk o x⟩
    · intro ρ hρ
      obtain ⟨z, z', rfl, hz, hz'⟩ := n3pBInCtx2 _ ρ hρ
      obtain ⟨x, rfl⟩ := And.right (And.right hz)
      obtain ⟨y, rfl⟩ := And.right (And.right hz')
      exact ⟨rfl, rfl, _, n3pBToGat_bin A junk c x y⟩
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := n3pBArgs_env A junk ρ n ρ hρ
      refine ⟨⟨rfl, rfl, _, n3pBToGat_ev A junk v q.1⟩, ?_⟩
      change (n3pBToGat A junk).ev (n3pBEnv v) (n3pBEnc q.1) =
        (n3pBToGat A junk).ev (n3pBEnv v) (n3pBEnc q.2)
      rw [n3pBToGat_ev, n3pBToGat_ev, hA q hq v]

/-- Conversely, modelhood of the actual presentation gives the native laws. -/
theorem n3pBToGat_reflect {n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (hM : (n3pBToGat A junk).IsModel (n3pBPres nu nb n E)) : r15DescBinaryHolds A E := by
  intro q hq η
  have hm : n3pBAx q ∈ n3pBPres nu nb n E :=
    List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)))
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
  have hD := hM k _ hk
  have hx := (hD (n3pBEnv η) (n3pBEnv_argsIn A junk (n3pBEnv η) n η)).2
  rw [n3pBToGat_ev, n3pBToGat_ev] at hx
  exact Option.some.inj hx

theorem n3pBToGat_iff {n : Nat}
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    (n3pBToGat A junk).IsModel (n3pBPres nu nb n E) ↔ r15DescBinaryHolds A E :=
  ⟨n3pBToGat_reflect A junk E, n3pBToGat_isModel A junk E⟩

end model

/-! ## Actual GAT migration along unary/binary symbol maps -/

section migration

variable {nu nb mu mb n : Nat}

def n3pBUImg (σu : Fin nu → Fin mu) (o : Fin nu) : GmImg := .op (.op ((σu o).val + 1) [.var 0])

def n3pBBImg {mu : Nat} (σb : Fin nb → Fin mb) (b : Fin nb) : GmImg :=
  .op (.op (mu + (σb b).val + 1) [.var 0, .var 1])

/-- The actual GAT morphism of a pair of symbol maps; axioms have no image. -/
def n3pBMorph (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    GmMorph :=
  .sort r15DescSort :: (List.ofFn (n3pBUImg σu) ++
    (List.ofFn (n3pBBImg (mu := mu) σb) ++ E.map (fun _ => GmImg.none)))

theorem n3pBMorph_get_un (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (o : Fin nu) : (n3pBMorph σu σb E)[o.val + 1]? = some (n3pBUImg σu o) := by
  have hlt : o.val < (List.ofFn (n3pBUImg σu)).length := by
    rw [List.length_ofFn]; exact o.isLt
  show (List.ofFn (n3pBUImg σu) ++
    (List.ofFn (n3pBBImg (mu := mu) σb) ++ E.map (fun _ => GmImg.none)))[o.val]? = _
  rw [List.getElem?_append_left hlt, List.getElem?_ofFn, dite_eq_left o.isLt]
  all_goals rfl

theorem n3pBMorph_get_bin (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (b : Fin nb) : (n3pBMorph σu σb E)[nu + b.val + 1]? = some (n3pBBImg (mu := mu) σb b) := by
  have hge : (List.ofFn (n3pBUImg σu)).length ≤ nu + b.val := by
    rw [List.length_ofFn]; exact Nat.le_add_right nu b.val
  have hlt : b.val < (List.ofFn (n3pBBImg (mu := mu) σb)).length := by
    rw [List.length_ofFn]; exact b.isLt
  show (List.ofFn (n3pBUImg σu) ++
    (List.ofFn (n3pBBImg (mu := mu) σb) ++ E.map (fun _ => GmImg.none)))[nu + b.val]? = _
  rw [List.getElem?_append_right hge, List.length_ofFn, Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt, List.getElem?_ofFn, dite_eq_left b.isLt]
  all_goals rfl

theorem n3pBMorph_image_un (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (o : Fin nu) : gmOpImg (n3pBMorph σu σb E) (o.val + 1) = .op ((σu o).val + 1) [.var 0] := by
  simp only [gmOpImg, n3pBMorph_get_un, n3pBUImg]

theorem n3pBMorph_image_bin (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (b : Fin nb) :
    gmOpImg (n3pBMorph σu σb E) (nu + b.val + 1) = .op (mu + (σb b).val + 1) [.var 0, .var 1] := by
  simp only [gmOpImg, n3pBMorph_get_bin, n3pBBImg]

/-- The actual `gmTm` translation of an encoded term is the encoded
symbol-translated term, on both binary arguments. -/
theorem n3pBMorph_enc (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {k : Nat} (t : r15DescBinaryTerm (Fin nu) (Fin nb) k) :
    gmTm (n3pBMorph σu σb E) (n3pBEnc t) = n3pBEnc (nu := mu) (n3pBMap σu σb t) := by
  induction t with
  | var i => rfl
  | unary o t ih =>
    simp only [n3pBEnc, n3pBMap, gmTm_op, List.map_cons, List.map_nil, n3pBMorph_image_un,
      gmInst_op, gmInst_var, List.getD_cons_zero, ih]
  | binary c s t ihs iht =>
    simp only [n3pBEnc, n3pBMap, gmTm_op, List.map_cons, List.map_nil, n3pBMorph_image_bin,
      gmInst_op, gmInst_var, List.getD_cons_zero, List.getD_cons_succ, ihs, iht]

theorem n3pBMorph_length (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    (n3pBMorph σu σb E).length = (n3pBPres nu nb n E).length := by
  simp [n3pBMorph, n3pBPres]

theorem n3pBShape_of {P : Pres} {F : GmMorph} (hlen : F.length = P.length)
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

theorem n3pBMorph_shape (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    gmShape (n3pBPres nu nb n E) (n3pBMorph σu σb E) = true := by
  apply n3pBShape_of (n3pBMorph_length σu σb E)
  intro k D hk
  rcases k with _ | k
  · simp only [n3pBPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact ⟨_, rfl, rfl⟩
  · rcases n3pBPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨hnk, q, hq, rfl⟩
    · exact ⟨_, n3pBMorph_get_un σu σb E o, rfl⟩
    · exact ⟨_, n3pBMorph_get_bin σu σb E c, rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j, k = nu + nb + j := ⟨k - (nu + nb), by omega⟩
      subst hj
      have hjE : j < E.length := by
        have hk' := lt_of_getElem?_some hk
        have hlen : (n3pBPres nu nb n E).length = nu + (nb + E.length) + 1 := by
          simp [n3pBPres] <;> omega
        omega
      have hge : (List.ofFn (n3pBUImg σu)).length ≤ nu + nb + j := by
        rw [List.length_ofFn]; omega
      have hge' : (List.ofFn (n3pBBImg (mu := mu) σb)).length ≤
          nu + nb + j - (List.ofFn (n3pBUImg σu)).length := by
        rw [List.length_ofFn, List.length_ofFn]; omega
      refine ⟨GmImg.none, ?_, rfl⟩
      show (List.ofFn (n3pBUImg σu) ++ (List.ofFn (n3pBBImg (mu := mu) σb) ++
        E.map (fun _ => GmImg.none)))[nu + nb + j]? = some GmImg.none
      rw [List.getElem?_append_right hge, List.getElem?_append_right hge', List.getElem?_map]
      have hidx : nu + nb + j - (List.ofFn (n3pBUImg σu)).length -
          (List.ofFn (n3pBBImg (mu := mu) σb)).length = j := by
        rw [List.length_ofFn, List.length_ofFn]; omega
      rw [hidx, List.getElem?_eq_getElem hjE]
      all_goals rfl

/-- **Binary morphism validity.** If every translated source equation is a
target equation, the pair of symbol maps is a well-formed GAT morphism. -/
theorem n3pBMorph_WF (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hE : ∀ q ∈ E, (n3pBMap σu σb q.1, n3pBMap σu σb q.2) ∈ E') :
    gmWF (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pBMorph σu σb E) := by
  refine ⟨n3pBMorph_shape σu σb E, ?_⟩
  intro k D hk
  rcases k with _ | k
  · simp only [n3pBPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact r15DescSort_derivable (n3pBPres_sort E') .teleNil
  · rcases n3pBPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨_, q, hq, rfl⟩
    · show Derivable (n3pBPres mu mb n E')
        (.tm (gmCtx (n3pBMorph σu σb E) [r15DescSort]) (gmOpImg (n3pBMorph σu σb E) (o.val + 1))
          (gmSrt (n3pBMorph σu σb E) r15DescSort))
      rw [n3pBMorph_image_un]
      exact n3pBEnc_derivable (n := 1) (n3pBPres_sort E') (n3pBPres_un E') (n3pBPres_bin E')
        (.unary (σu o) (.var 0) : r15DescBinaryTerm (Fin mu) (Fin mb) 1)
    · show Derivable (n3pBPres mu mb n E')
        (.tm (gmCtx (n3pBMorph σu σb E) [r15DescSort, r15DescSort])
          (gmOpImg (n3pBMorph σu σb E) (nu + c.val + 1)) (gmSrt (n3pBMorph σu σb E) r15DescSort))
      rw [n3pBMorph_image_bin]
      exact n3pBEnc_derivable (n := 2) (n3pBPres_sort E') (n3pBPres_un E') (n3pBPres_bin E')
        (.binary (σb c) (.var 0) (.var 1) : r15DescBinaryTerm (Fin mu) (Fin mb) 2)
    · have hd := n3pBAx_pres E' (hE q hq)
      have hctx : gmCtx (n3pBMorph σu σb E) (n3pBCtx n) = n3pBCtx n := by
        unfold gmCtx n3pBCtx
        rw [List.map_replicate]
        all_goals rfl
      show Derivable (n3pBPres mu mb n E')
        (.tmEq (gmCtx (n3pBMorph σu σb E) (n3pBCtx n)) (gmTm (n3pBMorph σu σb E) (n3pBEnc q.1))
          (gmTm (n3pBMorph σu σb E) (n3pBEnc q.2)) (gmSrt (n3pBMorph σu σb E) r15DescSort))
      rw [hctx, n3pBMorph_enc, n3pBMorph_enc]
      exact hd

/-- Migrated binary operations on two typed arguments are those of the
restricted native algebra. -/
theorem n3pBMorph_square_bin {X : Type u} (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (A : r15DescBinaryAlg (Fin mu) (Fin mb) X) (junk : Nat → List (Option X) → Option X)
    (c : Fin nb) (x y : X) :
    (gmSetModel (n3pBMorph σu σb E) (n3pBToGat A junk)).op (nu + c.val + 1) [some x, some y] =
      some ((n3pBRestrict σu σb A).binary c x y) := by
  change (n3pBToGat A junk).toModel.gmEvC [some x, some y]
    (gmOpImg (n3pBMorph σu σb E) (nu + c.val + 1)) = _
  rw [n3pBMorph_image_bin]
  change (n3pBToGat A junk).op (mu + (σb c).val + 1) [some x, some y] = _
  rw [n3pBToGat_bin]
  all_goals rfl

theorem n3pBMorph_square_un {X : Type u} (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (A : r15DescBinaryAlg (Fin mu) (Fin mb) X) (junk : Nat → List (Option X) → Option X)
    (o : Fin nu) (x : X) :
    (gmSetModel (n3pBMorph σu σb E) (n3pBToGat A junk)).op (o.val + 1) [some x] =
      some ((n3pBRestrict σu σb A).unary.op o x) := by
  change (n3pBToGat A junk).toModel.gmEvC [some x] (gmOpImg (n3pBMorph σu σb E) (o.val + 1)) = _
  rw [n3pBMorph_image_un]
  change (n3pBToGat A junk).op ((σu o).val + 1) [some x] = _
  rw [n3pBToGat_un]
  all_goals rfl

/-- Restriction of an actual model of the target along the binary morphism
is an actual model of the source presentation. -/
theorem n3pBMorph_model {V : Type u} [Inhabited V] (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hE : ∀ q ∈ E, (n3pBMap σu σb q.1, n3pBMap σu σb q.2) ∈ E') {N : SetModel V}
    (hN : N.IsModel (n3pBPres mu mb n E')) :
    (gmSetModel (n3pBMorph σu σb E) N).IsModel (n3pBPres nu nb n E) :=
  gmSet_isModel (Pres.scoped_of_WF (n3pBPres_WF mu mb n E')) (n3pBMorph_WF σu σb E E' hE) hN

end migration

/-! ## Asymmetric and nested controls -/

/-- Negation (unary) and implication (binary, asymmetric) on `Bool`. -/
def n3pImpAlg : r15DescBinaryAlg (Fin 1) (Fin 1) Bool :=
  ⟨⟨fun _ => Bool.not⟩, fun _ x y => !x || y⟩

abbrev n3pX : r15DescBinaryTerm (Fin 1) (Fin 1) 2 := .var 0
abbrev n3pY : r15DescBinaryTerm (Fin 1) (Fin 1) 2 := .var 1

def n3pImp (s t : r15DescBinaryTerm (Fin 1) (Fin 1) 2) : r15DescBinaryTerm (Fin 1) (Fin 1) 2 :=
  .binary 0 s t

/-- A true law in two variables: `x → (y → x) = y → (y → y)`. -/
def n3pImpLaws : List (r15DescBinaryTerm (Fin 1) (Fin 1) 2 × r15DescBinaryTerm (Fin 1) (Fin 1) 2) :=
  [(n3pImp n3pX (n3pImp n3pY n3pX), n3pImp n3pY (n3pImp n3pY n3pY))]

theorem n3pImp_holds : r15DescBinaryHolds n3pImpAlg n3pImpLaws := by
  intro q hq η
  simp only [n3pImpLaws, List.mem_singleton] at hq
  subst q
  show (!(η 0) || (!(η 1) || η 0)) = (!(η 1) || (!(η 1) || η 1))
  cases η 0 <;> cases η 1 <;> rfl

def n3pImpPres : Pres := n3pBPres 1 1 2 n3pImpLaws

theorem n3pImpPres_WF : n3pImpPres.WF := n3pBPres_WF 1 1 2 n3pImpLaws

def n3pImpModel : SetModel (Option Bool) := n3pBToGat n3pImpAlg (fun _ _ => none)

theorem n3pImpModel_isModel : n3pImpModel.IsModel n3pImpPres :=
  n3pBToGat_isModel n3pImpAlg _ n3pImpLaws n3pImp_holds

def n3pEnvTF : Fin 2 → Bool := fun i => if i.val = 0 then true else false

/-- **Swapped arguments are detected.** `x → y = y → x` is not derivable in
the actual presentation: it fails in an actual model of it. -/
theorem n3pImp_swap_underivable :
    ¬ Derivable n3pImpPres (.tmEq (n3pBCtx 2) (n3pBEnc (n3pImp n3pX n3pY))
      (n3pBEnc (n3pImp n3pY n3pX)) r15DescSort) := by
  intro hd
  have h := SetModel.gat_sound_of_WF n3pImpPres_WF n3pImpModel_isModel hd
  have hx := (h (n3pBEnv n3pEnvTF)
    (n3pBEnv_argsIn n3pImpAlg _ (n3pBEnv n3pEnvTF) 2 n3pEnvTF)).2
  have hev := n3pBToGat_ev n3pImpAlg (fun _ _ => none) n3pEnvTF (n3pImp n3pX n3pY)
  have hev' := n3pBToGat_ev n3pImpAlg (fun _ _ => none) n3pEnvTF (n3pImp n3pY n3pX)
  have h2 := (hev.symm.trans hx).trans hev'
  exact absurd (Option.some.inj h2) (by decide)

/-- The true law is derivable, by the actual axiom rule. -/
theorem n3pImp_law_derivable :
    Derivable n3pImpPres (.tmEq (n3pBCtx 2) (n3pBEnc (n3pImp n3pX (n3pImp n3pY n3pX)))
      (n3pBEnc (n3pImp n3pY (n3pImp n3pY n3pY))) r15DescSort) :=
  n3pBAx_pres n3pImpLaws (List.Mem.head _)

/-- The original checker accepts the explicit axiom-instance tree for the
true law and rejects the same tree for the swapped goal. -/
theorem n3pImp_checker :
    check n3pImpPres (.tmEq (n3pBCtx 2) (n3pBEnc (n3pImp n3pX (n3pImp n3pY n3pX)))
        (n3pBEnc (n3pImp n3pY (n3pImp n3pY n3pY))) r15DescSort)
      (axD n3pImpPres (n3pBCtx 2) 3 [.var 0, .var 1]) = true ∧
    check n3pImpPres (.tmEq (n3pBCtx 2) (n3pBEnc (n3pImp n3pX n3pY))
        (n3pBEnc (n3pImp n3pY n3pX)) r15DescSort)
      (axD n3pImpPres (n3pBCtx 2) 3 [.var 0, .var 1]) = false := by
  constructor <;> decide +kernel

/-- An actual model of the swapped-law presentation would contradict the
native asymmetry. -/
theorem n3pImp_swap_noModel (junk : Nat → List (Option Bool) → Option Bool) :
    ¬ (n3pBToGat n3pImpAlg junk).IsModel (n3pBPres 1 1 2 [(n3pImp n3pX n3pY, n3pImp n3pY n3pX)]) := by
  intro h
  have hl := n3pBToGat_reflect n3pImpAlg junk _ h _ (List.Mem.head _) n3pEnvTF
  exact absurd hl (by decide)

/-- Native transport of implication through negation: both inputs and the
output are transported. -/
def n3pImpChart : r15DescBinaryAlg Unit Unit Bool := ⟨r15DescBoolOverlap, fun _ x y => !x || y⟩

def n3pImpGlue : r15DescBinaryAlg Unit (Sum Unit Unit) Bool :=
  r15DescBinaryGlue n3pImpChart n3pImpChart r15DescFlipIso

theorem n3pImpGlue_values :
    n3pImpGlue.binary (.inr ()) false true = true ∧
      n3pImpGlue.binary (.inr ()) true false = false ∧
      n3pImpGlue.binary (.inr ()) true true = false := ⟨rfl, rfl, rfl⟩

/-- Transport that swaps the two inputs is wrong on this asymmetric operation. -/
theorem n3pImp_swappedTransport :
    r15DescFlipIso.invFun (n3pImpChart.binary () (r15DescFlipIso.toFun true)
      (r15DescFlipIso.toFun false)) ≠ n3pImpGlue.binary (.inr ()) false true := by decide

/-- Transport that drops the second input is wrong as well. -/
theorem n3pImp_missingInput :
    r15DescFlipIso.invFun (n3pImpChart.binary () (r15DescFlipIso.toFun false)
      (r15DescFlipIso.toFun false)) ≠ n3pImpGlue.binary (.inr ()) false true := by decide

/-- A nested term mixing unary and binary operations, evaluated through the
proved right-chart descent map at a nonconstant environment. -/
def n3pNested : r15DescBinaryTerm Unit Unit 2 :=
  .binary () (.unary () (.var 0)) (.binary () (.var 1) (.var 0))

theorem n3pNested_transport (η : Fin 2 → Bool) :
    (r15DescBinaryGlue_right n3pImpChart n3pImpChart r15DescFlipIso).unaryIso.toFun
        (r15DescBinaryEval (r15DescBinaryRestrict Sum.inr n3pImpGlue) η n3pNested) =
      r15DescBinaryEval n3pImpChart
        (fun i => (r15DescBinaryGlue_right n3pImpChart n3pImpChart r15DescFlipIso).unaryIso.toFun
          (η i)) n3pNested :=
  r15DescBinaryIso_eval _ η n3pNested

end TreeCalculus.Gat

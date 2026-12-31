/-
N3 push, workstream E (unary instance): executable translation of checked
certificates along an actual presentation change.

Pipeline, on the same input throughout:

1. **Raw input.** Words and equation lists have a `List Nat` serialization;
   `n3pDecodeEqs` validates symbol bounds and lengths. Round-trip and
   malformed rejection are proved.
2. **Obligation production.** For a symbol map `σ : Fin n → Fin m`, source laws
   `E` and target laws `E'`, `n3pOblD` produces the actual obligation
   derivations of the accepted morphism checker: one for the sort, one per
   operation, and for each source law an axiom instance at the position of
   its translation in `E'`, found by linear search (`n3pIdx`). The search
   work is counted separately (`n3pOblSearch`, equation comparisons).
3. **Validation and translation.** `n3pTranslate` runs the repository's own
   `gmCheck`, `gmRegular` and `check` on the source certificate, then the
   accepted proof translator `gmD`, then the original `check` on the
   produced target certificate. Nothing is assumed accepted.

`n3pOblD_accepted` proves that for every input satisfying law containment the
produced obligations pass the actual `gmCheck` and `gmRegular`.
`n3pTranslate_complete` and `n3pTranslate_sound` identify the produced output
with `gmD` and prove it is accepted by the target checker; `n3pTranslate_holds`
gives its meaning in every model of the target.

Costs are kept separate: `n3pOblSearch` (equation comparisons during
production), `n3pDSize` (rule-node count of a derivation tree, ignoring the
size of embedded terms), and the serialized length of raw inputs. None of
these is EvalC of a tree program, allocation, or physical time.

Status: source draft, not compiled locally.
-/
import TreeCalculus.GatDescentPushPres

set_option autoImplicit false

namespace TreeCalculus.Gat

universe u v

/-! ## Raw serialization and validation -/

def n3pDecFin (n : Nat) (k : Nat) : Option (Fin n) := if h : k < n then some ⟨k, h⟩ else none

theorem n3pDecFin_val {n : Nat} (o : Fin n) : n3pDecFin n o.val = some o := by
  unfold n3pDecFin
  rw [dite_eq_left o.isLt]
  all_goals rfl

def n3pEncWord {n : Nat} (w : List (Fin n)) : List Nat := w.length :: w.map Fin.val

def n3pDecWordAux (n : Nat) : Nat → List Nat → Option (List (Fin n) × List Nat)
  | 0, rest => some ([], rest)
  | _ + 1, [] => none
  | len + 1, k :: rest =>
    match n3pDecFin n k, n3pDecWordAux n len rest with
    | some o, some (w, r) => some (o :: w, r)
    | _, _ => none

def n3pDecWord (n : Nat) : List Nat → Option (List (Fin n) × List Nat)
  | [] => none
  | len :: rest => n3pDecWordAux n len rest

theorem n3pDecWordAux_enc {n : Nat} (rest : List Nat) :
    ∀ w : List (Fin n), n3pDecWordAux n w.length (w.map Fin.val ++ rest) = some (w, rest)
  | [] => rfl
  | o :: w => by
    simp only [List.length_cons, List.map_cons, List.cons_append, n3pDecWordAux,
      n3pDecFin_val, n3pDecWordAux_enc rest w]

theorem n3pDecWord_enc {n : Nat} (w : List (Fin n)) (rest : List Nat) :
    n3pDecWord n (n3pEncWord w ++ rest) = some (w, rest) :=
  n3pDecWordAux_enc rest w

def n3pEncEqs {n : Nat} (E : List (List (Fin n) × List (Fin n))) : List Nat :=
  E.length :: E.flatMap (fun q => n3pEncWord q.1 ++ n3pEncWord q.2)

def n3pDecEqsAux (n : Nat) :
    Nat → List Nat → Option (List (List (Fin n) × List (Fin n)) × List Nat)
  | 0, rest => some ([], rest)
  | c + 1, l =>
    match n3pDecWord n l with
    | none => none
    | some (w1, r1) =>
      match n3pDecWord n r1 with
      | none => none
      | some (w2, r2) =>
        match n3pDecEqsAux n c r2 with
        | none => none
        | some (es, r3) => some ((w1, w2) :: es, r3)

/-- Validation of a serialized equation list: every symbol is in range and
the whole input is consumed. -/
def n3pDecodeEqs (n : Nat) : List Nat → Option (List (List (Fin n) × List (Fin n)))
  | [] => none
  | c :: rest =>
    match n3pDecEqsAux n c rest with
    | some (es, []) => some es
    | _ => none

theorem n3pDecEqsAux_enc {n : Nat} (rest : List Nat) :
    ∀ E : List (List (Fin n) × List (Fin n)),
      n3pDecEqsAux n E.length (E.flatMap (fun q => n3pEncWord q.1 ++ n3pEncWord q.2) ++ rest) =
        some (E, rest)
  | [] => rfl
  | q :: E => by
    have h1 := n3pDecWord_enc q.1
      (n3pEncWord q.2 ++ (E.flatMap (fun q => n3pEncWord q.1 ++ n3pEncWord q.2) ++ rest))
    have h2 := n3pDecWord_enc q.2
      (E.flatMap (fun q => n3pEncWord q.1 ++ n3pEncWord q.2) ++ rest)
    have h3 := n3pDecEqsAux_enc rest E
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, n3pDecEqsAux, h1, h2, h3,
      Prod.eta]

/-- **Round trip** of the raw format. -/
theorem n3pDecodeEqs_enc {n : Nat} (E : List (List (Fin n) × List (Fin n))) :
    n3pDecodeEqs n (n3pEncEqs E) = some E := by
  have h := n3pDecEqsAux_enc ([] : List Nat) E
  rw [List.append_nil] at h
  simp only [n3pDecodeEqs, n3pEncEqs, h]

/-- Malformed inputs are rejected: an out-of-range symbol, a truncated word,
and trailing garbage. -/
theorem n3pDecode_rejects :
    n3pDecodeEqs 1 [1, 2, 0, 1, 0] = none ∧ n3pDecodeEqs 1 [1, 2, 0] = none ∧
      n3pDecodeEqs 1 [1, 1, 0, 0, 7] = none ∧ n3pDecodeEqs 1 [1, 1, 0, 0] = some [([0], [])] := by
  decide

/-! ## Certificates and obligation production -/

/-- Typing derivation of a word of length `k` in the one-variable context. -/
def n3pWordD : Nat → Deriv
  | 0 => .var r15DescCtxD
  | k + 1 => .op (.argsCons (n3pWordD k) (.argsNil r15DescCtxD))

theorem n3pWordD_check {n : Nat} {P : Pres} (hs : P[0]? = some (.sort []))
    (hop : ∀ o : Fin n, P[o.val + 1]? = some n3pOpDecl) (os : List (Fin n)) :
    check P (.tm [r15DescSort] (n3pWord os) r15DescSort) (n3pWordD os.length) = true := by
  induction os with
  | nil => simp [n3pWordD, n3pWord, check, r15DescCtxD_check hs]
  | cons o os ih =>
    simpa [n3pWordD, n3pWord, check, hop o, n3pOpDecl, Srt.subst, r15DescSort, Tm.substL]
      using And.intro ih (r15DescCtxD_check hs)

theorem n3pWord_subst_id {n : Nat} (os : List (Fin n)) :
    (n3pWord os).subst [.var 0] = n3pWord os := by
  have hsc : (n3pWord os).scoped 1 = true := by
    induction os with
    | nil => rfl
    | cons o os ih => simpa only [n3pWord, Tm.scoped, Tm.scopedL, Bool.and_true] using ih
  have h := gm_subst_ids (n3pWord os) hsc
  simpa [gmIds] using h

/-- The accepted axiom-instance tree checks any axiom of this fragment. -/
theorem n3pAxD_check {n : Nat} {P : Pres} (hs : P[0]? = some (.sort []))
    {k : Nat} {q : List (Fin n) × List (Fin n)} (hq : P[k]? = some (n3pAx q)) :
    check P (.tmEq [r15DescSort] (n3pWord q.1) (n3pWord q.2) r15DescSort) (r15DescAxD k) = true := by
  simp [r15DescAxD, check, hq, n3pAx, n3pWord_subst_id, Srt.subst, r15DescSort, Tm.substL]
  exact r15DescCtxD_check hs

/-- First position of `q` in a list (the length if absent). -/
def n3pIdx {α : Type u} [DecidableEq α] (q : α) : List α → Nat
  | [] => 0
  | a :: l => if a = q then 0 else n3pIdx q l + 1

/-- Comparisons made by that linear search. -/
def n3pCmp {α : Type u} [DecidableEq α] (q : α) : List α → Nat
  | [] => 0
  | a :: l => if a = q then 1 else n3pCmp q l + 1

theorem n3pIdx_get {α : Type u} [DecidableEq α] (q : α) :
    ∀ l : List α, q ∈ l → l[n3pIdx q l]? = some q
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    by_cases ha : a = q
    · subst ha
      simp [n3pIdx]
    · have hq : q ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := n3pIdx_get q l hq
      simp [n3pIdx, ha, ih]

theorem n3pCmp_found {α : Type u} [DecidableEq α] (q : α) :
    ∀ l : List α, q ∈ l → n3pCmp q l = n3pIdx q l + 1
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    by_cases ha : a = q
    · simp [n3pCmp, n3pIdx, ha]
    · have hq : q ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      simp [n3pCmp, n3pIdx, ha, n3pCmp_found q l hq]

/-- The produced obligation derivations, in morphism order. -/
def n3pOblD (n m : Nat) (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
    (E' : List (List (Fin m) × List (Fin m))) : List Deriv :=
  .sortSym (.argsNil .teleNil) ::
    (List.replicate n (n3pWordD 1) ++
      E.map (fun q => r15DescAxD (m + n3pIdx (r15DescMapEq σ q) E' + 1)))

/-- Search work of the producer: equation comparisons. -/
def n3pOblSearch {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
    (E' : List (List (Fin m) × List (Fin m))) : Nat :=
  (E.map (fun q => n3pCmp (r15DescMapEq σ q) E')).sum

section oblig

variable {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
  (E' : List (List (Fin m) × List (Fin m)))

theorem n3pOblD_get_sort : (n3pOblD n m σ E E').getD 0 default = .sortSym (.argsNil .teleNil) :=
  rfl

theorem n3pOblD_get_op (o : Fin n) : (n3pOblD n m σ E E').getD (o.val + 1) default = n3pWordD 1 := by
  have hlt : o.val < (List.replicate n (n3pWordD 1)).length := by
    rw [List.length_replicate]; exact o.isLt
  rw [n3pOblD, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_replicate, ite_eq_left o.isLt]
  all_goals rfl

theorem n3pOblD_get_ax {j : Nat} {q : List (Fin n) × List (Fin n)} (hq : E[j]? = some q) :
    (n3pOblD n m σ E E').getD (n + j + 1) default =
      r15DescAxD (m + n3pIdx (r15DescMapEq σ q) E' + 1) := by
  have hge : (List.replicate n (n3pWordD 1)).length ≤ n + j := by
    rw [List.length_replicate]; exact Nat.le_add_right n j
  rw [n3pOblD, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
    List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_map, hq]
  all_goals rfl

/-- Position inversion for axioms, keeping the index. -/
theorem n3pPres_ax_index {k : Nat} {D : Decl} (hk : (n3pPres n E)[k + 1]? = some D)
    (hnk : n ≤ k) : ∃ q, E[k - n]? = some q ∧ D = n3pAx q := by
  have hge : (List.replicate n n3pOpDecl).length ≤ k := by
    rw [List.length_replicate]; exact hnk
  have hk' : (List.replicate n n3pOpDecl ++ E.map n3pAx)[k]? = some D := hk
  rw [List.getElem?_append_right hge, List.length_replicate, List.getElem?_map] at hk'
  cases hq : E[k - n]? with
  | none =>
    rw [hq] at hk'
    first
      | cases hk'
      | simp at hk'
  | some q =>
    rw [hq] at hk'
    exact ⟨q, rfl, (Option.some.inj hk').symm⟩

/-- **The produced obligations pass the repository's actual morphism checker
and regularity test**, for every input satisfying law containment. -/
theorem n3pOblD_accepted (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E') :
    gmCheck (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') = true ∧
      gmRegular (n3pPres n E) (n3pOblD n m σ E E') = true := by
  constructor
  · simp only [gmCheck, Bool.and_eq_true]
    refine ⟨n3pMorph_shape σ E, ?_⟩
    apply List.all_eq_true.2
    intro k hk
    have hlt := List.mem_range.1 hk
    obtain ⟨D, hD⟩ : ∃ D, (n3pPres n E)[k]? = some D := ⟨_, List.getElem?_eq_getElem hlt⟩
    simp only [hD]
    rcases k with _ | k
    · simp only [n3pPres, List.getElem?_cons_zero, Option.some.injEq] at hD
      subst D
      rw [n3pOblD_get_sort]
      all_goals rfl
    · rcases n3pPres_lookup E hD with ⟨o, rfl, rfl⟩ | ⟨hnk, _, _, _⟩
      · rw [n3pOblD_get_op]
        show check (n3pPres m E')
          (.tm (gmCtx (n3pMorph σ E) [r15DescSort]) (gmOpImg (n3pMorph σ E) (o.val + 1))
            (gmSrt (n3pMorph σ E) r15DescSort)) (n3pWordD 1) = true
        rw [n3pMorph_image]
        exact n3pWordD_check (n3pPres_sort m E') (n3pPres_op m E') [σ o]
      · obtain ⟨q, hq, rfl⟩ := n3pPres_ax_index E hD hnk
        obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
        have hq' : E[j]? = some q := by
          have : n + j - n = j := Nat.add_sub_cancel_left n j
          rw [this] at hq
          exact hq
        rw [n3pOblD_get_ax σ E E' hq']
        have hmem : r15DescMapEq σ q ∈ E' := hE q (List.mem_of_getElem? hq')
        have hpos := n3pPres_ax m E' (n3pIdx_get _ E' hmem)
        show check (n3pPres m E')
          (.tmEq (gmCtx (n3pMorph σ E) [r15DescSort]) (gmTm (n3pMorph σ E) (n3pWord q.1))
            (gmTm (n3pMorph σ E) (n3pWord q.2)) (gmSrt (n3pMorph σ E) r15DescSort))
          (r15DescAxD (m + n3pIdx (r15DescMapEq σ q) E' + 1)) = true
        rw [n3pMorph_word, n3pMorph_word]
        exact n3pAxD_check (n3pPres_sort m E') hpos
  · simp only [gmRegular]
    apply List.all_eq_true.2
    intro k hk
    have hlt := List.mem_range.1 hk
    obtain ⟨D, hD⟩ : ∃ D, (n3pPres n E)[k]? = some D := ⟨_, List.getElem?_eq_getElem hlt⟩
    simp only [hD]
    rcases k with _ | k
    · simp only [n3pPres, List.getElem?_cons_zero, Option.some.injEq] at hD
      subst D
      rfl
    · rcases n3pPres_lookup E hD with ⟨o, rfl, rfl⟩ | ⟨_, q, _, rfl⟩
      · rw [n3pOblD_get_op]
        all_goals rfl
      · rfl

end oblig

/-! ## Validation, translation and target checking -/

/-- Run the actual morphism checker, regularity test and source checker,
translate with the accepted `gmD`, and check the produced target tree. -/
def n3pTranslate (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv) :
    Option Deriv :=
  if (gmCheck P Q F ds && gmRegular P ds && check P J d) = true then
    if check Q (gmJ F J) (gmD P Q F ds J d) = true then some (gmD P Q F ds J d) else none
  else none

theorem n3pTranslate_sound {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement}
    {d d' : Deriv} (h : n3pTranslate P Q F ds J d = some d') : check Q (gmJ F J) d' = true := by
  unfold n3pTranslate at h
  split at h
  · split at h
    · next hc =>
      cases h
      exact hc
    · cases h
  · cases h

/-- On valid input the pipeline returns exactly the accepted `gmD` output. -/
theorem n3pTranslate_complete {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement}
    {d : Deriv} (hP : P.scoped = true) (hQ : Q.scoped = true)
    (hc : gmCheck P Q F ds = true) (hr : gmRegular P ds = true) (hd : check P J d = true)
    (hJ : gmArgsOK J) : n3pTranslate P Q F ds J d = some (gmD P Q F ds J d) := by
  have ho := gmD_ok hP hQ hc hr d hd hJ
  unfold n3pTranslate
  rw [hc, hr, hd, ho]
  all_goals rfl

/-- **End to end** for the unary fragment: for every symbol map with law
containment and every accepted source certificate, the pipeline produces a
target certificate accepted by the original checker. -/
theorem n3pPipeline {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
    (E' : List (List (Fin m) × List (Fin m))) (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E')
    {J : Judgement} (hJ : gmArgsOK J) {d : Deriv} (hd : check (n3pPres n E) J d = true) :
    ∃ d', n3pTranslate (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d =
        some d' ∧ check (n3pPres m E') (gmJ (n3pMorph σ E) J) d' = true := by
  have hacc := n3pOblD_accepted σ E E' hE
  have h := n3pTranslate_complete (n3pPres_scoped n E) (n3pPres_scoped m E') hacc.1 hacc.2 hd hJ
  exact ⟨_, h, n3pTranslate_sound h⟩

/-- The produced certificate's judgement holds in every actual model of the
target presentation. -/
theorem n3pTranslate_holds {V : Type u} [Inhabited V] {m : Nat}
    {E' : List (List (Fin m) × List (Fin m))} {P : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d d' : Deriv}
    (h : n3pTranslate P (n3pPres m E') F ds J d = some d') {N : SetModel V}
    (hN : N.IsModel (n3pPres m E')) : N.Holds (gmJ F J) :=
  SetModel.gat_sound_of_WF (n3pPres_WF m E') hN (check_sound d' (n3pTranslate_sound h))

/-! ## Rule-node size -/

/-- Rule nodes of a derivation tree (embedded terms are not counted). -/
def n3pDSize : Deriv → Nat
  | .teleNil => 1
  | .teleCons a b => n3pDSize a + n3pDSize b + 1
  | .sortSym d => n3pDSize d + 1
  | .var d => n3pDSize d + 1
  | .op d => n3pDSize d + 1
  | .conv _ a b => n3pDSize a + n3pDSize b + 1
  | .refl d => n3pDSize d + 1
  | .symm d => n3pDSize d + 1
  | .trans _ a b => n3pDSize a + n3pDSize b + 1
  | .convEq _ a b => n3pDSize a + n3pDSize b + 1
  | .opCong d => n3pDSize d + 1
  | .ax _ _ d => n3pDSize d + 1
  | .sortRefl d => n3pDSize d + 1
  | .sortSymm d => n3pDSize d + 1
  | .sortTrans _ a b => n3pDSize a + n3pDSize b + 1
  | .sortCong d => n3pDSize d + 1
  | .sortAx _ _ d => n3pDSize d + 1
  | .argsNil d => n3pDSize d + 1
  | .argsCons a b => n3pDSize a + n3pDSize b + 1
  | .argsEqNil d => n3pDSize d + 1
  | .argsEqCons a b => n3pDSize a + n3pDSize b + 1

/-! ## Concrete controls: equivalent presentations, different search costs -/

def n3pSrcLaws : List (List (Fin 1) × List (Fin 1)) := [([0, 0], [])]

def n3pSig : Fin 1 → Fin 2 := fun _ => 1

/-- Two target presentations with the same laws in different orders. -/
def n3pTgtA : List (List (Fin 2) × List (Fin 2)) := [([1, 1], []), ([0], [0, 0])]
def n3pTgtB : List (List (Fin 2) × List (Fin 2)) := [([0], [0, 0]), ([1, 1], [])]

theorem n3pTgtA_contain : ∀ q ∈ n3pSrcLaws, r15DescMapEq n3pSig q ∈ n3pTgtA := by decide
theorem n3pTgtB_contain : ∀ q ∈ n3pSrcLaws, r15DescMapEq n3pSig q ∈ n3pTgtB := by decide

/-- The source judgement and its actual accepted certificate (axiom at 2). -/
def n3pSrcJ : Judgement :=
  .tmEq [r15DescSort] (n3pWord ([0, 0] : List (Fin 1))) (n3pWord ([] : List (Fin 1))) r15DescSort

theorem n3pSrc_check : check (n3pPres 1 n3pSrcLaws) n3pSrcJ (r15DescAxD 2) = true :=
  n3pAxD_check (n3pPres_sort 1 n3pSrcLaws) (q := ([0, 0], [])) (n3pPres_ax 1 n3pSrcLaws (j := 0) rfl)

/-- Both routes produce accepted target certificates of the same translated
judgement. -/
theorem n3pRoutes_accepted :
    (∃ d', n3pTranslate (n3pPres 1 n3pSrcLaws) (n3pPres 2 n3pTgtA) (n3pMorph n3pSig n3pSrcLaws)
        (n3pOblD 1 2 n3pSig n3pSrcLaws n3pTgtA) n3pSrcJ (r15DescAxD 2) = some d' ∧
      check (n3pPres 2 n3pTgtA) (gmJ (n3pMorph n3pSig n3pSrcLaws) n3pSrcJ) d' = true) ∧
    (∃ d', n3pTranslate (n3pPres 1 n3pSrcLaws) (n3pPres 2 n3pTgtB) (n3pMorph n3pSig n3pSrcLaws)
        (n3pOblD 1 2 n3pSig n3pSrcLaws n3pTgtB) n3pSrcJ (r15DescAxD 2) = some d' ∧
      check (n3pPres 2 n3pTgtB) (gmJ (n3pMorph n3pSig n3pSrcLaws) n3pSrcJ) d' = true) :=
  ⟨n3pPipeline n3pSig n3pSrcLaws n3pTgtA n3pTgtA_contain (J := n3pSrcJ) trivial n3pSrc_check,
    n3pPipeline n3pSig n3pSrcLaws n3pTgtB n3pTgtB_contain (J := n3pSrcJ) trivial n3pSrc_check⟩

/-- **Different production costs.** The same translation needs one equation
comparison against presentation A and two against presentation B. -/
theorem n3pRoutes_search :
    n3pOblSearch n3pSig n3pSrcLaws n3pTgtA = 1 ∧ n3pOblSearch n3pSig n3pSrcLaws n3pTgtB = 2 := by
  decide

/-- The produced obligation witnesses have the same rule-node size. -/
theorem n3pRoutes_oblSize :
    ((n3pOblD 1 2 n3pSig n3pSrcLaws n3pTgtA).map n3pDSize).sum =
      ((n3pOblD 1 2 n3pSig n3pSrcLaws n3pTgtB).map n3pDSize).sum := by
  decide

/-- The serialized raw targets have equal length. -/
theorem n3pRoutes_rawLength : (n3pEncEqs n3pTgtA).length = (n3pEncEqs n3pTgtB).length := by
  decide

theorem n3pHolds_congr {O : Type v} {X : Type u} (A : r15DescAlg O X)
    (L L' : List (List O × List O)) (h : ∀ q, q ∈ L ↔ q ∈ L') :
    r15DescHolds A L ↔ r15DescHolds A L' :=
  ⟨fun hL q hq => hL q ((h q).2 hq), fun hL q hq => hL q ((h q).1 hq)⟩

/-- The two targets are semantically equivalent for every embedded algebra:
the same algebras are actual GAT models of both. -/
theorem n3pRoutes_equivalent {X : Type u} (A : r15DescAlg (Fin 2) X)
    (junk : Nat → List (Option X) → Option X) :
    (n3pToGat A junk).IsModel (n3pPres 2 n3pTgtA) ↔ (n3pToGat A junk).IsModel (n3pPres 2 n3pTgtB) := by
  have hmem : ∀ q, q ∈ n3pTgtA ↔ q ∈ n3pTgtB := by
    intro q
    simp only [n3pTgtA, n3pTgtB, List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm
  constructor
  · intro h
    exact n3pToGat_isModel A junk _
      ((n3pHolds_congr A _ _ hmem).1 (n3pToGat_reflect A junk _ h))
  · intro h
    exact n3pToGat_isModel A junk _
      ((n3pHolds_congr A _ _ hmem).2 (n3pToGat_reflect A junk _ h))

/-! ## Rejection controls -/

/-- A tampered certificate (pointing at an operation declaration instead of
the axiom) is rejected by the source checker, so nothing is produced. -/
theorem n3pReject_tampered :
    n3pTranslate (n3pPres 1 n3pSrcLaws) (n3pPres 2 n3pTgtA) (n3pMorph n3pSig n3pSrcLaws)
      (n3pOblD 1 2 n3pSig n3pSrcLaws n3pTgtA) n3pSrcJ (r15DescAxD 1) = none := by
  have hbad : check (n3pPres 1 n3pSrcLaws) n3pSrcJ (r15DescAxD 1) = false := by decide
  unfold n3pTranslate
  rw [hbad]
  simp

/-- An invalid translation: mapping the symbol to `0` sends the source law to
`([0,0],[])`, which is not a target law, so the actual morphism checker
rejects the produced obligations. -/
theorem n3pReject_invalidMap :
    gmCheck (n3pPres 1 n3pSrcLaws) (n3pPres 2 n3pTgtA) (n3pMorph (fun _ => (0 : Fin 2)) n3pSrcLaws)
      (n3pOblD 1 2 (fun _ => (0 : Fin 2)) n3pSrcLaws n3pTgtA) = false := by
  decide

/-- A stale certificate: after the source law changes, the old tree no
longer checks. -/
theorem n3pReject_stale :
    check (n3pPres 1 [([0], [0])]) n3pSrcJ (r15DescAxD 2) = false := by
  decide

end TreeCalculus.Gat

/-
# Splitting the answers of calls by their type

`SealingSplit` splits a hole of a data type where a run would inspect it, but
the answers of calls, the neutrals of `EvalN` and `EvalA`, stay sealed: a run
that reads the shape of an answer is refused (`ktestT` is, by `runN` and by
`walkA`). Here a hole `h` may be marked as a function to naturals,
`h : D → Nat`, and the answer of a call `h a` is split by the constructors of
`Nat` where the run would read its shape: it is `zero`, `△`, or `succ n'`,
`△ △ n'`. The predecessor `n'` is written as the answer of applying the neutral
to `△`, which is what disp's evaluator answers on `△ △ n'` (the K rule); it is
itself a neutral of type `Nat`, split in turn if the run reads it. As `EvalA`
records its K-discard assumptions, a run here records assumptions on answers
(`NAssm`, with `SatN`), and the answer of a call is rewritten by them (`res`).
The walker splits lazily, restarting under each new assumption, and returns a
binary decision tree of runs.

* `NAssm`, `SatN`, `res`, `fill_res`        assumptions "the filling of `ν` is `zero`" and "is
                                            `succ` of its predecessor", fillings meeting them, and
                                            answers rewritten by them, which fill the same way
* `EvalR`                                   disp's evaluation on trees with holes and neutrals,
                                            under assumptions on the answers of calls
* `EvalR.fill`                              **one run stands for every filling that meets its
                                            assumptions and whose calls answer**, at the sealed
                                            count plus what disp charges for the calls
* `runR`, `runR_sound`, `runR_stuck`        the walker under assumptions, which names the neutral of
                                            type `Nat` it would have to read; sound
* `SDec`, `SDec.paths`, `SDec.select`, `SDec.Typed`   decision trees, their branches with
                                            assumptions, the branch a filling takes, and typed
                                            answers along it
* `SDec.select_mem`, `SDec.select_sat`, `SDec.eq_select_of_sat`   **every filling with typed
                                            answers meets the assumptions of exactly one branch**
* `runSR`, `runSR_sound`, `runSR_wt`, `SDec.typed_of_wt`   the splitting walker, sound branch by
                                            branch; it splits only answers of functions to naturals
                                            and predecessors of successors, so answers typed on every
                                            argument are typed along every path
* `runSR_complete_fill`, `runSR_complete_fill_typed`   **every filling with typed answers runs as
                                            the one branch it takes**, at that branch's count plus
                                            what disp charges for its calls
* `ktestT_split`, `ktestT_zero_of_head`, `ktestT_zero`, `ktestT_typed`   **`λh. △ (h △) △ △`**:
                                            refused by `runN`, by `walkA` and by this walker with `h`
                                            unmarked; with `h : Nat → Nat`, split in two, `zero` on both
                                            branches; so `zero`, at cost `8` or `9` plus `kc h m`, for
                                            every `h` whose answer on `△` is a natural
* `ansPeel2T_split`                         a split two deep, through a predecessor; and no split
                                            where the run reads no answer

Not proved here. Only answers are split: holes are not (that is `runS`, in
`SealingSplit`), and the K-discard on an unmarked neutral is still refused, as in
`EvalN`; `EvalR` does not also branch there as `EvalA` does, and the two kinds
of assumption are not combined. The only answer type is `Nat`, and a hole is
marked for all its calls. Coverage needs `φ` to answer predecessors (`PredOK`;
disp's own answers do): the predecessor is written as the answer of `ν △`, so
the successor assumption mentions `φ` there. That answer is not a call the run
makes; it is in no list of calls and costs nothing. `TypedAns` asks for natural
answers on every argument; `SDec.Typed` asks it only of the answers split on the
path a filling takes, and `ktestT_zero_of_head` shows that the example reads
only whether one answer is `zero` or a successor. There is no completeness
beyond the fuel and the depth of splitting, nothing says every branch is taken
by some filling (no check prevents a second split of an answer already split),
and there are no analogues of `EvalA.answers_of_run` and `EvalA.fill_iff`.
Parametricity across a split of an answer is not proved (`SplitParam` does it
for holes). Whether disp's walker can split answers this way is not checked.
-/
import TreeCalculus.SealingK
import TreeCalculus.SealingSplit

namespace TreeCalculus
namespace Tree

open NTree

/-! ## Assumptions on the answers of calls -/

/-- An assumption a sealed run makes when it would read the shape of a neutral
of type `Nat` (the answer of a call of a function to naturals, or the
predecessor of one assumed to be a successor): its filling is `zero`
(`zero = true`), or `succ` of the predecessor (`zero = false`). -/
structure NAssm (V : Type) where
  val : NTree V
  zero : Bool
  deriving DecidableEq, Repr

namespace NAssm
variable {V : Type}

/-- The predecessor of a neutral assumed to be a successor `△ △ n`, written as
the answer of applying it to `△`, which is `n`. -/
def pred (ν : NTree V) : NTree V := .app ν .leaf

/-- What the assumption says the neutral is: `△`, or `△ △ (pred ν)`. -/
def pat (A : NAssm V) : NTree V := if A.zero then .leaf else .fork .leaf (pred A.val)

/-- The assumption holds for the filling `σ`, `φ`. -/
def Holds (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (A : NAssm V) : Prop :=
  NTree.fill σ φ A.val = NTree.fill σ φ A.pat

end NAssm

/-- Every assumption in `E` holds for the filling `σ`, `φ`. -/
def SatN {V : Type} (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (E : List (NAssm V)) : Prop :=
  ∀ A ∈ E, A.Holds σ φ

theorem satN_append {V : Type} {σ : V → Tree} {φ : Tree → Tree → Tree × Nat}
    {E F : List (NAssm V)} : SatN σ φ (E ++ F) ↔ SatN σ φ E ∧ SatN σ φ F := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha

section Resolve
variable {V : Type} [DecidableEq V]

/-- The first assumption on `ν`, if any. -/
def look : List (NAssm V) → NTree V → Option Bool
  | [], _ => none
  | A :: E, ν => if A.val = ν then some A.zero else look E ν

theorem look_mem : ∀ {E : List (NAssm V)} {ν : NTree V} {z : Bool}, look E ν = some z →
    (⟨ν, z⟩ : NAssm V) ∈ E
  | [], _, _, h => by simp [look] at h
  | A :: E, ν, z, h => by
    simp only [look] at h
    split at h
    · rename_i e
      cases h
      subst e
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (look_mem h)

/-- Rewrite a neutral by the assumptions, as far as they go: `△` if it is
assumed zero, `△ △ p` if it is assumed a successor, `p` being its predecessor
rewritten in turn. -/
def resolve (E : List (NAssm V)) : Nat → NTree V → NTree V
  | 0, ν => ν
  | k + 1, ν =>
    match look E ν with
    | none => ν
    | some true => .leaf
    | some false => .fork .leaf (resolve E k (NAssm.pred ν))

/-- The answer of a call under the assumptions `E`. -/
def res (E : List (NAssm V)) (ν : NTree V) : NTree V := resolve E E.length ν

/-- Under the assumptions, rewriting does not change the filling. -/
theorem fill_resolve {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {E : List (NAssm V)}
    (hE : SatN σ φ E) : ∀ (k : Nat) (ν : NTree V),
      NTree.fill σ φ (resolve E k ν) = NTree.fill σ φ ν
  | 0, _ => rfl
  | k + 1, ν => by
    simp only [resolve]
    rcases hl : look E ν with _ | _ | _
    · rfl
    · have := hE _ (look_mem hl)
      simp only [NAssm.Holds, NAssm.pat, Bool.false_eq_true, ↓reduceIte] at this
      rw [this]
      simp only [NTree.fill]
      rw [fill_resolve hE k]
    · have := hE _ (look_mem hl)
      simp only [NAssm.Holds, NAssm.pat, ↓reduceIte] at this
      rw [this]

theorem fill_res {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {E : List (NAssm V)}
    (hE : SatN σ φ E) (ν : NTree V) : NTree.fill σ φ (res E ν) = NTree.fill σ φ ν :=
  fill_resolve hE _ ν

end Resolve

/-! ## Sealed runs whose calls answer by the assumptions -/

/-- disp's evaluation on trees with holes and neutrals, under assumptions `E`
on the answers of calls. It is `EvalN` (in the branch-mode form of `EvalA`,
without the K-discard's branching) except that the answer of a call is
rewritten by `E`: a call assumed to answer `zero` answers `△`, one assumed to
answer a successor answers `△ △ p`, with `p` its predecessor, rewritten in turn.
The run may then read those answers as it reads any data. `EvalR E true x z`
evaluates `x z` as a branch of an S step. -/
inductive EvalR {V : Type} [DecidableEq V] (E : List (NAssm V)) :
    Bool → NTree V → NTree V → NTree V → Nat → List (Call V) → Prop where
  | br {x z r n cs} : isNeu x = false → EvalR E false x z r n cs →
      EvalR E true x z r (kcN x n) cs
  | brn {x z} : isNeu x = true → EvalR E true x z (res E (.app x z)) 0 [⟨x, z, true⟩]
  | leaf (z) : EvalR E false .leaf z (.stem z) 0 []
  | stem (u z) : EvalR E false (.stem u) z (.fork u z) 0 []
  | k (y z) : EvalR E false (.fork .leaf y) z y 1 []
  | sk {x y z w n cs} : EvalR E true x z (.fork .leaf w) n cs →
      EvalR E false (.fork (.stem x) y) z w (n + 1) cs
  | s {x y z xz yz r n1 n2 n3 cs1 cs2 cs3} : EvalR E true x z xz n1 cs1 → NotK xz →
      EvalR E true y z yz n2 cs2 → EvalR E false xz yz r n3 cs3 →
      EvalR E false (.fork (.stem x) y) z r (n1 + n2 + n3 + 1) (cs1 ++ cs2 ++ cs3)
  | tleaf (w x y) : EvalR E false (.fork (.fork w x) y) .leaf w 1 []
  | tstem {w x y u r n cs} : EvalR E false x u r n cs →
      EvalR E false (.fork (.fork w x) y) (.stem u) r (n + 1) cs
  | tfork {w x y u v yu r n1 n2 cs1 cs2} :
      EvalR E false y u yu n1 cs1 → EvalR E false yu v r n2 cs2 →
      EvalR E false (.fork (.fork w x) y) (.fork u v) r (n1 + n2 + 1) (cs1 ++ cs2)
  | app {f a} : isNeu f = true → EvalR E false f a (res E (.app f a)) 0 [⟨f, a, false⟩]

namespace EvalR
variable {V : Type} [DecidableEq V] {E : List (NAssm V)}

/-- A function that runs, and is not neutral, is written as a constant function
exactly when its filling is. -/
theorem kc_fill {x z r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false x z r n cs) (hx : isNeu x = false) (σ : V → Tree)
    (φ : Tree → Tree → Tree × Nat) (m : Nat) : kc (NTree.fill σ φ x) m = kcN x m := by
  cases h <;> simp_all [kc, kcN, isKLit, isKN, NTree.fill, isNeu]

/-- A function written as a constant function makes no calls. -/
theorem nil_of_isKN {x z r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false x z r n cs) (hk : isKN x = true) : cs = [] := by
  cases h with
  | app hf => cases x <;> simp_all [isKN, isNeu]
  | _ => simp_all [isKN]

theorem kc_fill_charges {x z r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false x z r n cs) (hx : isNeu x = false) (σ : V → Tree)
    (φ : Tree → Tree → Tree × Nat) :
    kc (NTree.fill σ φ x) (n + charges σ φ cs) = kcN x n + charges σ φ cs := by
  rw [h.kc_fill hx σ φ]
  unfold kcN
  split
  · rw [h.nil_of_isKN (by assumption)]; rfl
  · rfl

/-- **One sealed run stands for every run that meets its assumptions**, in the
form with the branch mode. -/
theorem fill_br {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E br a b r n cs) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat)
    (hφ : Answers σ φ cs) (hE : SatN σ φ E) :
    (br = false → EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r)
      (n + charges σ φ cs)) ∧
    (br = true → ∃ m, EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r) m ∧
      kc (NTree.fill σ φ a) m = n + charges σ φ cs) := by
  induction h with
  | @br x z r n cs hx h1 ih =>
    refine ⟨(fun e => nomatch e), fun _ => ⟨_, (ih hφ).1 rfl, ?_⟩⟩
    exact h1.kc_fill_charges hx σ φ
  | @brn x z hx =>
    refine ⟨(fun e => nomatch e), fun _ => ⟨(φ (NTree.fill σ φ x) (NTree.fill σ φ z)).2, ?_, ?_⟩⟩
    · rw [fill_res hE]; exact hφ _ (List.mem_singleton_self _)
    · simp [charges, charge]
  | leaf z => exact ⟨fun _ => .leaf _, (fun e => nomatch e)⟩
  | stem u z => exact ⟨fun _ => .stem _ _, (fun e => nomatch e)⟩
  | k y z => exact ⟨fun _ => .k _ _, (fun e => nomatch e)⟩
  | @sk x y z w n cs h1 ih =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨m, e1, e2⟩ := (ih hφ).2 rfl
    have := EvalDisp.sk (y := NTree.fill σ φ y) e1
    rw [e2] at this
    simp only [NTree.fill]
    rw [show n + 1 + charges σ φ cs = n + charges σ φ cs + 1 by omega]
    exact this
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 h1 hnk h2 h3 ih1 ih2 ih3 =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨h12, hφ3⟩ := EvalN.answers_append hφ
    obtain ⟨hφ1, hφ2⟩ := EvalN.answers_append h12
    obtain ⟨m1, d1, c1⟩ := (ih1 hφ1).2 rfl
    obtain ⟨m2, d2, c2⟩ := (ih2 hφ2).2 rfl
    have d3 := (ih3 hφ3).1 rfl
    have := EvalDisp.s d1 (hnk.fill σ φ) d2 d3
    rw [c1, c2] at this
    simp only [NTree.fill]
    rw [charges_append, charges_append]
    rw [show n1 + n2 + n3 + 1 + (charges σ φ cs1 + charges σ φ cs2 + charges σ φ cs3)
      = n1 + charges σ φ cs1 + (n2 + charges σ φ cs2) + (n3 + charges σ φ cs3) + 1 by omega]
    exact this
  | tleaf w x y => exact ⟨fun _ => .tleaf _ _ _, (fun e => nomatch e)⟩
  | @tstem w x y u r n cs _ ih =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    simp only [NTree.fill]
    rw [show n + 1 + charges σ φ cs = n + charges σ φ cs + 1 by omega]
    exact .tstem ((ih hφ).1 rfl)
  | @tfork w x y u v yu r n1 n2 cs1 cs2 _ _ ih1 ih2 =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨hφ1, hφ2⟩ := EvalN.answers_append hφ
    simp only [NTree.fill]
    rw [charges_append,
      show n1 + n2 + 1 + (charges σ φ cs1 + charges σ φ cs2)
        = n1 + charges σ φ cs1 + (n2 + charges σ φ cs2) + 1 by omega]
    exact .tfork ((ih1 hφ1).1 rfl) ((ih2 hφ2).1 rfl)
  | @app f a _ =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    have hc := hφ _ (List.mem_singleton_self _)
    rw [fill_res hE]
    simp only [charges_cons, charges_nil, charge, NTree.fill]
    simpa using hc

/-- **One sealed run stands for every run that meets its assumptions and whose
calls answer.** If the run under the assumptions `E` goes from `a` and `b` to
`r` at sealed count `n` with calls `cs`, then for every filling `σ` of the holes
and every `φ` under which the assumptions hold and which gives disp's answer and
cost on each call in `cs`, disp's evaluator runs on the filled inputs to the
filled result, at `n` plus what disp charges for the calls. -/
theorem fill {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false a b r n cs) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat)
    (hφ : Answers σ φ cs) (hE : SatN σ φ E) :
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r) (n + charges σ φ cs) :=
  (h.fill_br σ φ hφ hE).1 rfl

end EvalR

/-! ## The walker under assumptions -/

/-- What a run under assumptions ends in: a result with its count and calls, a
neutral of type `Nat` whose shape it would have to read, or a refusal (or no
more fuel). -/
inductive RBlk (V : Type) where
  | done (r : NTree V) (n : Nat) (cs : List (Call V))
  | stuck (ν : NTree V)
  | fail
  deriving DecidableEq

section Walker
variable {V : Type} [DecidableEq V]

/-- A neutral of type `Nat` that the walker may split: the answer of a call of a
hole `v` with `ty v = true` (a function to naturals), or the predecessor of a
neutral already assumed to be a successor. -/
def splittable (ty : V → Bool) (E : List (NAssm V)) : NTree V → Bool
  | .app (.hole v) _ => ty v
  | .app ν .leaf => look E ν == some false
  | _ => false

theorem splittable_cases {ty : V → Bool} {E : List (NAssm V)} {ν : NTree V}
    (h : splittable ty E ν = true) :
    (∃ v a, ν = .app (.hole v) a ∧ ty v = true) ∨
      (∃ μ, ν = NAssm.pred μ ∧ look E μ = some false) := by
  match ν, h with
  | .app (.hole v) a, h => exact .inl ⟨v, a, rfl, h⟩
  | .app .leaf .leaf, h | .app (.stem _) .leaf, h | .app (.fork _ _) .leaf, h
  | .app (.app _ _) .leaf, h => exact .inr ⟨_, rfl, by simpa [splittable] using h⟩

/-- Block on `ν` if it may be split, otherwise refuse. -/
def blockOn (ty : V → Bool) (E : List (NAssm V)) (ν : NTree V) : RBlk V :=
  if splittable ty E ν then .stuck ν else .fail

/-- The value the K-discard would have to read: the head of a fork, or the value. -/
def kHead : NTree V → NTree V
  | .fork f _ => f
  | t => t

/-- **The walker under assumptions**, with fuel: sealed evaluation in which the
answer of a call is rewritten by the assumptions `E`. Where it would have to read
the shape of a neutral (apply it as a function, triage on it, apply a fork with
it at the head, or test it at the K-discard) it names that neutral if it may be
split, and refuses otherwise. With `br = true` it evaluates a branch of an S step. -/
def runR (ty : V → Bool) (E : List (NAssm V)) : Nat → Bool → NTree V → NTree V → RBlk V
  | 0, _, _, _ => .fail
  | n + 1, true, x, z =>
    if isNeu x then
      if splittable ty E x then .stuck x else .done (res E (.app x z)) 0 [⟨x, z, true⟩]
    else
      match runR ty E n false x z with
      | .done r m cs => .done r (kcN x m) cs
      | .stuck ν => .stuck ν
      | .fail => .fail
  | _ + 1, false, .leaf, z => .done (.stem z) 0 []
  | _ + 1, false, .stem u, z => .done (.fork u z) 0 []
  | _ + 1, false, .hole v, z => .done (res E (.app (.hole v) z)) 0 [⟨.hole v, z, false⟩]
  | _ + 1, false, .app f a, z =>
    if splittable ty E (.app f a) then .stuck (.app f a)
    else .done (res E (.app (.app f a) z)) 0 [⟨.app f a, z, false⟩]
  | _ + 1, false, .fork .leaf y, _ => .done y 1 []
  | n + 1, false, .fork (.stem x) y, z =>
    match runR ty E n true x z with
    | .done xz n1 cs1 =>
      match xz with
      | .fork .leaf w => .done w (n1 + 1) cs1
      | xz =>
        if notKb xz then
          match runR ty E n true y z with
          | .done yz n2 cs2 =>
            match runR ty E n false xz yz with
            | .done r n3 cs3 => .done r (n1 + n2 + n3 + 1) (cs1 ++ cs2 ++ cs3)
            | .stuck ν => .stuck ν
            | .fail => .fail
          | .stuck ν => .stuck ν
          | .fail => .fail
        else blockOn ty E (kHead xz)
    | .stuck ν => .stuck ν
    | .fail => .fail
  | _ + 1, false, .fork (.fork w _) _, .leaf => .done w 1 []
  | n + 1, false, .fork (.fork _ x) _, .stem u =>
    match runR ty E n false x u with
    | .done r k cs => .done r (k + 1) cs
    | .stuck ν => .stuck ν
    | .fail => .fail
  | n + 1, false, .fork (.fork _ _) y, .fork u v =>
    match runR ty E n false y u with
    | .done yu n1 cs1 =>
      match runR ty E n false yu v with
      | .done r n2 cs2 => .done r (n1 + n2 + 1) (cs1 ++ cs2)
      | .stuck ν => .stuck ν
      | .fail => .fail
    | .stuck ν => .stuck ν
    | .fail => .fail
  | _ + 1, false, .fork (.fork _ _) _, .hole _ => .fail
  | _ + 1, false, .fork (.fork _ _) _, .app f a => blockOn ty E (.app f a)
  | _ + 1, false, .fork (.hole _) _, _ => .fail
  | _ + 1, false, .fork (.app f a) _, _ => blockOn ty E (.app f a)

theorem blockOn_ne_done {ty : V → Bool} {E : List (NAssm V)} {ν r : NTree V} {n : Nat}
    {cs : List (Call V)} : blockOn ty E ν ≠ .done r n cs := by
  unfold blockOn; split <;> simp

/-- **The walker is sound**: what it finds is a run under the assumptions. -/
theorem runR_sound (ty : V → Bool) (E : List (NAssm V)) : ∀ (n : Nat) (br : Bool)
    (a b r : NTree V) (k : Nat) (cs : List (Call V)),
    runR ty E n br a b = .done r k cs → EvalR E br a b r k cs := by
  intro n
  induction n with
  | zero => intro br a b r k cs h; simp [runR] at h
  | succ n ih =>
    intro br a b r k cs h
    match br, a, b with
    | true, x, z =>
      simp only [runR] at h
      split at h
      · rename_i hx
        split at h
        · cases h
        · simp only [RBlk.done.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .brn hx
      · rename_i hx
        rcases h1 : runR ty E n false x z with ⟨r', m, cs'⟩ | ν | _ <;>
          simp only [h1, reduceCtorEq, RBlk.done.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .br (by simpa using hx) (ih _ _ _ _ _ _ h1)
    | false, .leaf, z =>
      simp [runR] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .leaf z
    | false, .stem u, z =>
      simp [runR] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .stem u z
    | false, .hole v, z =>
      simp [runR] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .app rfl
    | false, .app f a, z =>
      simp only [runR] at h
      split at h
      · cases h
      · simp only [RBlk.done.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .app rfl
    | false, .fork .leaf y, z =>
      simp [runR] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .k y z
    | false, .fork (.stem x) y, z =>
      simp only [runR] at h
      rcases hx : runR ty E n true x z with ⟨xz, n1, cs1⟩ | ν | _ <;>
        simp only [hx, reduceCtorEq] at h
      match xz, h with
      | .fork .leaf w, h =>
        simp only [RBlk.done.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .sk (ih _ _ _ _ _ _ hx)
      | .fork (.hole _) _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h blockOn_ne_done
      | .fork (.app _ _) _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h blockOn_ne_done
      | .hole _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h blockOn_ne_done
      | .app _ _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h blockOn_ne_done
      | .leaf, h | .stem _, h | .fork (.stem _) _, h | .fork (.fork _ _) _, h =>
        simp only [notKb, ↓reduceIte] at h
        rcases hy : runR ty E n true y z with ⟨yz, n2, cs2⟩ | ν | _ <;>
          simp only [hy, reduceCtorEq] at h
        split at h
        · rename_i r' n3 cs3 h3
          simp only [RBlk.done.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s (ih _ _ _ _ _ _ hx) rfl (ih _ _ _ _ _ _ hy) (ih _ _ _ _ _ _ h3)
        · cases h
        · cases h
    | false, .fork (.fork w x) y, .leaf =>
      simp [runR] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .tleaf w x y
    | false, .fork (.fork w x) y, .stem u =>
      simp only [runR] at h
      rcases hx : runR ty E n false x u with ⟨r', k', cs'⟩ | ν | _ <;>
        simp only [hx, reduceCtorEq, RBlk.done.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .tstem (ih _ _ _ _ _ _ hx)
    | false, .fork (.fork w x) y, .fork u v =>
      simp only [runR] at h
      rcases hy : runR ty E n false y u with ⟨yu, n1, cs1⟩ | ν | _ <;>
        simp only [hy, reduceCtorEq] at h
      rcases h2 : runR ty E n false yu v with ⟨r', n2, cs2⟩ | ν | _ <;>
        simp only [h2, reduceCtorEq, RBlk.done.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .tfork (ih _ _ _ _ _ _ hy) (ih _ _ _ _ _ _ h2)
    | false, .fork (.fork _ _) _, .hole _ => simp [runR] at h
    | false, .fork (.fork _ _) _, .app _ _ => exact absurd h blockOn_ne_done
    | false, .fork (.hole _) _, _ => simp [runR] at h
    | false, .fork (.app _ _) _, _ => exact absurd h blockOn_ne_done

/-- The walker names only neutrals it may split. -/
theorem runR_stuck {ty : V → Bool} {E : List (NAssm V)} : ∀ {n : Nat} {br : Bool}
    {a b ν : NTree V}, runR ty E n br a b = .stuck ν → splittable ty E ν = true := by
  intro n
  induction n with
  | zero => intro br a b ν h; simp [runR] at h
  | succ n ih =>
    intro br a b ν h
    have hb : ∀ {μ : NTree V}, blockOn ty E μ = .stuck ν → splittable ty E ν = true := by
      intro μ h
      unfold blockOn at h
      split at h
      · cases h; assumption
      · cases h
    match br, a, b with
    | true, x, z =>
      simp only [runR] at h
      split at h
      · split at h
        · cases h; assumption
        · cases h
      · rcases h1 : runR ty E n false x z with ⟨r', m, cs'⟩ | ν' | _ <;>
          simp only [h1, reduceCtorEq, RBlk.stuck.injEq] at h
        subst h; exact ih h1
    | false, .leaf, z | false, .stem u, z | false, .hole v, z | false, .fork .leaf y, z =>
      simp [runR] at h
    | false, .app f a, z =>
      simp only [runR] at h
      split at h
      · cases h; assumption
      · cases h
    | false, .fork (.stem x) y, z =>
      simp only [runR] at h
      rcases hx : runR ty E n true x z with ⟨xz, n1, cs1⟩ | ν' | _ <;>
        simp only [hx, reduceCtorEq, RBlk.stuck.injEq] at h
      · match xz, h with
        | .fork .leaf w, h => cases h
        | .fork (.hole _) _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact hb h
        | .fork (.app _ _) _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact hb h
        | .hole _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact hb h
        | .app _ _, h => simp only [notKb, Bool.false_eq_true, ↓reduceIte] at h; exact hb h
        | .leaf, h | .stem _, h | .fork (.stem _) _, h | .fork (.fork _ _) _, h =>
          simp only [notKb, ↓reduceIte] at h
          rcases hy : runR ty E n true y z with ⟨yz, n2, cs2⟩ | ν' | _ <;>
            simp only [hy, reduceCtorEq, RBlk.stuck.injEq] at h
          · split at h
            · cases h
            · rename_i ν' h3
              simp only [RBlk.stuck.injEq] at h
              subst h; exact ih h3
            · cases h
          · subst h; exact ih hy
      · subst h; exact ih hx
    | false, .fork (.fork w x) y, .leaf => simp [runR] at h
    | false, .fork (.fork w x) y, .stem u =>
      simp only [runR] at h
      rcases hx : runR ty E n false x u with ⟨r', k', cs'⟩ | ν' | _ <;>
        simp only [hx, reduceCtorEq, RBlk.stuck.injEq] at h
      subst h; exact ih hx
    | false, .fork (.fork w x) y, .fork u v =>
      simp only [runR] at h
      rcases hy : runR ty E n false y u with ⟨yu, n1, cs1⟩ | ν' | _ <;>
        simp only [hy, reduceCtorEq, RBlk.stuck.injEq] at h
      · rcases h2 : runR ty E n false yu v with ⟨r', n2, cs2⟩ | ν' | _ <;>
          simp only [h2, reduceCtorEq, RBlk.stuck.injEq] at h
        subst h; exact ih h2
      · subst h; exact ih hy
    | false, .fork (.fork _ _) _, .hole _ => simp [runR] at h
    | false, .fork (.fork _ _) _, .app _ _ => exact hb h
    | false, .fork (.hole _) _, _ => simp [runR] at h
    | false, .fork (.app _ _) _, _ => exact hb h

end Walker

/-! ## Decision trees of runs, split at the answers of calls -/

/-- A finite decision tree: `split ν t e` goes on with `t` when the filling of
the neutral `ν` is `zero`, and with `e` when it is a successor. -/
inductive SDec (V α : Type) where
  | done : α → SDec V α
  | split : NTree V → SDec V α → SDec V α → SDec V α
  deriving DecidableEq, Repr

/-- `φ` answers a successor applied to `△` with its predecessor, as disp's
evaluator does (`Truthful.predOK`). -/
def PredOK (φ : Tree → Tree → Tree × Nat) : Prop := ∀ w, (φ (.fork .leaf w) .leaf).1 = w

theorem Truthful.predOK {φ : Tree → Tree → Tree × Nat} (hφ : Truthful φ) : PredOK φ :=
  fun w => congrArg Prod.fst (hφ _ _ _ _ (.k w .leaf))

/-- The holes `v` with `ty v = true` are functions whose answers, on every
argument, are naturals. -/
def TypedAns {V : Type} (ty : V → Bool) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) : Prop :=
  ∀ v, ty v = true → ∀ t, IsNat (φ (σ v) t).1

theorem satN_cons {V : Type} {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {A : NAssm V}
    {E : List (NAssm V)} : SatN σ φ (A :: E) ↔ A.Holds σ φ ∧ SatN σ φ E := by
  constructor
  · intro h
    exact ⟨h A (List.mem_cons_self ..), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  · rintro ⟨h1, h2⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1
    · exact h2 b hb

/-- The zero assumption holds exactly when the neutral fills to `△`. -/
theorem holds_zero {V : Type} {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {ν : NTree V} :
    (⟨ν, true⟩ : NAssm V).Holds σ φ ↔ NTree.fill σ φ ν = .leaf := by
  simp [NAssm.Holds, NAssm.pat, NTree.fill]

/-- The successor assumption holds for a successor, when `φ` answers
predecessors; and only for a successor. -/
theorem holds_succ {V : Type} {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {ν : NTree V}
    (hφ : PredOK φ) {n : Tree} (hn : NTree.fill σ φ ν = .fork .leaf n) :
    (⟨ν, false⟩ : NAssm V).Holds σ φ := by
  simp only [NAssm.Holds, NAssm.pat, Bool.false_eq_true, ↓reduceIte, NAssm.pred, NTree.fill]
  rw [hn, hφ]

theorem holds_succ_ne {V : Type} {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {ν : NTree V}
    (h : (⟨ν, false⟩ : NAssm V).Holds σ φ) : NTree.fill σ φ ν ≠ .leaf := by
  simp only [NAssm.Holds, NAssm.pat, Bool.false_eq_true, ↓reduceIte] at h
  rw [h]; simp [NTree.fill]

theorem isNat_succ_of_ne {t : Tree} (h : IsNat t) (hz : t ≠ .leaf) :
    ∃ n, t = .fork .leaf n := by
  cases h with
  | zero => exact absurd rfl hz
  | succ _ => exact ⟨_, rfl⟩

namespace SDec
variable {V α : Type}

/-- The branches of the tree: for each leaf, the assumptions on its path. -/
def paths : SDec V α → List (List (NAssm V) × α)
  | done a => [([], a)]
  | split ν t e => (paths t).map (fun p => (⟨ν, true⟩ :: p.1, p.2)) ++
      (paths e).map (fun p => (⟨ν, false⟩ :: p.1, p.2))

/-- The branch that the filling `σ`, `φ` takes. -/
def select (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) : SDec V α → List (NAssm V) × α
  | done a => ([], a)
  | split ν t e =>
    if NTree.fill σ φ ν = .leaf then (⟨ν, true⟩ :: (select σ φ t).1, (select σ φ t).2)
    else (⟨ν, false⟩ :: (select σ φ e).1, (select σ φ e).2)

/-- **The answers are typed along the path the filling takes**: every neutral
split on that path is filled by a natural. -/
def Typed (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) : SDec V α → Prop
  | done _ => True
  | split ν t e => IsNat (NTree.fill σ φ ν) ∧
      (if NTree.fill σ φ ν = .leaf then Typed σ φ t else Typed σ φ e)

/-- **The branches cover every filling**: the branch a filling takes is a branch. -/
theorem select_mem (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) :
    ∀ t : SDec V α, select σ φ t ∈ paths t
  | done a => List.mem_singleton_self _
  | split ν t e => by
    simp only [select, paths]
    split
    · exact List.mem_append_left _ (List.mem_map_of_mem (select_mem σ φ t))
    · exact List.mem_append_right _ (List.mem_map_of_mem (select_mem σ φ e))

/-- **A filling with typed answers meets the assumptions of the branch it takes.** -/
theorem select_sat {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} (hφ : PredOK φ) :
    ∀ t : SDec V α, Typed σ φ t → SatN σ φ (select σ φ t).1
  | done _, _ => fun _ h => nomatch h
  | split ν t e, ⟨hn, ht⟩ => by
    simp only [select]
    split
    · rename_i hz
      rw [ite_eq_left hz] at ht
      exact satN_cons.mpr ⟨holds_zero.mpr hz, select_sat hφ t ht⟩
    · rename_i hz
      rw [ite_eq_right hz] at ht
      obtain ⟨n, hn'⟩ := isNat_succ_of_ne hn hz
      exact satN_cons.mpr ⟨holds_succ hφ hn', select_sat hφ e ht⟩

/-- **Exactly one branch**: a branch whose assumptions a filling meets is the
branch it takes. -/
theorem eq_select_of_sat {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} :
    ∀ (t : SDec V α) (p : List (NAssm V) × α), p ∈ paths t → SatN σ φ p.1 → p = select σ φ t
  | done a, p, hp, _ => List.mem_singleton.mp hp
  | split ν t e, p, hp, hs => by
    simp only [paths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2⟩ := satN_cons.mp hs
      have hz := holds_zero.mp h1
      simp only [select, hz, ↓reduceIte]
      rw [← eq_select_of_sat t q hq h2]
    · obtain ⟨h1, h2⟩ := satN_cons.mp hs
      have hz := holds_succ_ne h1
      simp only [select, hz, ↓reduceIte]
      rw [← eq_select_of_sat e q hq h2]

/-- Every split of the tree is on a neutral the walker may split, given the
assumptions above it. -/
def WT [DecidableEq V] (ty : V → Bool) : List (NAssm V) → SDec V α → Prop
  | _, done _ => True
  | E, split ν t e => splittable ty E ν = true ∧ WT ty (E ++ [⟨ν, true⟩]) t ∧
      WT ty (E ++ [⟨ν, false⟩]) e

/-- **Typed answers are typed along every path.** If the holes `ty` marks are
functions to naturals, every neutral a well-formed tree splits is filled by a
natural on the path a filling takes (when `φ` answers predecessors). -/
theorem typed_of_wt [DecidableEq V] {ty : V → Bool} {σ : V → Tree}
    {φ : Tree → Tree → Tree × Nat} (hty : TypedAns ty σ φ) (hφ : PredOK φ) :
    ∀ (t : SDec V α) (E : List (NAssm V)), WT ty E t → SatN σ φ E →
      (∀ A ∈ E, IsNat (NTree.fill σ φ A.val)) → Typed σ φ t
  | done _, _, _, _, _ => trivial
  | split ν t e, E, ⟨hs, ht, he⟩, hE, hN => by
    have hn : IsNat (NTree.fill σ φ ν) := by
      rcases splittable_cases hs with ⟨v, a, rfl, hv⟩ | ⟨μ, rfl, hl⟩
      · exact hty v hv _
      · have hm := look_mem hl
        have h1 := hE _ hm
        have h2 := hN _ hm
        simp only [NAssm.Holds, NAssm.pat, Bool.false_eq_true, ↓reduceIte, NTree.fill] at h1
        rw [h1] at h2
        cases h2; assumption
    refine ⟨hn, ?_⟩
    have hN' : ∀ z, ∀ A ∈ E ++ [⟨ν, z⟩], IsNat (NTree.fill σ φ A.val) := by
      intro z A hA
      rcases List.mem_append.mp hA with hA | hA
      · exact hN A hA
      · rcases List.mem_singleton.mp hA with rfl; exact hn
    split
    · rename_i hz
      exact typed_of_wt hty hφ t _ ht
        (satN_append.mpr ⟨hE, satN_cons.mpr ⟨holds_zero.mpr hz, fun _ h => nomatch h⟩⟩) (hN' _)
    · rename_i hz
      obtain ⟨n, hn'⟩ := isNat_succ_of_ne hn hz
      exact typed_of_wt hty hφ e _ he
        (satN_append.mpr ⟨hE, satN_cons.mpr ⟨holds_succ hφ hn', fun _ h => nomatch h⟩⟩) (hN' _)

end SDec

/-! ## The splitting walker for answers -/

section SplitWalker
variable {V : Type} [DecidableEq V]

/-- **The splitting walker for answers.** Run `a b` under the assumptions `E`
with the walker `runR` (fuel `fuel`). Where it would read the shape of a
neutral of type `Nat`, split: go on under the assumption that it is `zero`, and
under the assumption that it is a successor, up to `d` splits deep. The answer,
if every branch ends, is the decision tree of runs. -/
def runSR (ty : V → Bool) (fuel : Nat) :
    Nat → List (NAssm V) → NTree V → NTree V → Option (SDec V (Res V))
  | 0, _, _, _ => none
  | d + 1, E, a, b =>
    match runR ty E fuel false a b with
    | .done r n cs => some (.done (r, n, cs))
    | .stuck ν =>
      match runSR ty fuel d (E ++ [⟨ν, true⟩]) a b, runSR ty fuel d (E ++ [⟨ν, false⟩]) a b with
      | some t, some e => some (.split ν t e)
      | _, _ => none
    | .fail => none

theorem runSR_split {ty : V → Bool} {fuel d : Nat} {E : List (NAssm V)} {a b : NTree V}
    {T : SDec V (Res V)} (h : runSR ty fuel (d + 1) E a b = some T) :
    (∃ r n cs, runR ty E fuel false a b = .done r n cs ∧ T = .done (r, n, cs)) ∨
    (∃ ν t e, runR ty E fuel false a b = .stuck ν ∧
      runSR ty fuel d (E ++ [⟨ν, true⟩]) a b = some t ∧
      runSR ty fuel d (E ++ [⟨ν, false⟩]) a b = some e ∧ T = .split ν t e) := by
  simp only [runSR] at h
  rcases hr : runR ty E fuel false a b with ⟨r, n, cs⟩ | ν | _ <;>
    simp only [hr, reduceCtorEq, Option.some.injEq] at h
  · exact .inl ⟨r, n, cs, rfl, h.symm⟩
  · rcases h1 : runSR ty fuel d (E ++ [⟨ν, true⟩]) a b with _ | t <;>
    rcases h2 : runSR ty fuel d (E ++ [⟨ν, false⟩]) a b with _ | e <;>
      simp only [h1, h2, reduceCtorEq, Option.some.injEq] at h
    exact .inr ⟨ν, t, e, rfl, h1, h2, h.symm⟩

/-- **The splitting walker is sound**: each branch is a run under the assumptions
on its path. -/
theorem runSR_sound (ty : V → Bool) (fuel : Nat) : ∀ (d : Nat) (E : List (NAssm V))
    (a b : NTree V) (T : SDec V (Res V)), runSR ty fuel d E a b = some T →
    ∀ p ∈ T.paths, EvalR (E ++ p.1) false a b p.2.1 p.2.2.1 p.2.2.2 := by
  intro d
  induction d with
  | zero => intro E a b T h; simp [runSR] at h
  | succ d ih =>
    intro E a b T h p hp
    rcases runSR_split h with ⟨r, n, cs, hr, rfl⟩ | ⟨ν, t, e, _, ht, he, rfl⟩
    · obtain rfl := List.mem_singleton.mp hp
      simpa using runR_sound ty E fuel false a b r n cs hr
    · simp only [SDec.paths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · simpa using ih _ _ _ _ ht q hq
      · simpa using ih _ _ _ _ he q hq

/-- The splitting walker splits only neutrals it may split. -/
theorem runSR_wt {ty : V → Bool} {fuel : Nat} : ∀ {d : Nat} {E : List (NAssm V)}
    {a b : NTree V} {T : SDec V (Res V)}, runSR ty fuel d E a b = some T → T.WT ty E := by
  intro d
  induction d with
  | zero => intro E a b T h; simp [runSR] at h
  | succ d ih =>
    intro E a b T h
    rcases runSR_split h with ⟨r, n, cs, _, rfl⟩ | ⟨ν, t, e, hr, ht, he, rfl⟩
    · trivial
    · exact ⟨runR_stuck hr, ih ht, ih he⟩

/-- **Every filling with typed answers runs as the branch it takes.** Let the
splitting walker answer `a b` with the tree `T`, and let the filling `σ`, `φ`
have typed answers along the path it takes (`T.Typed σ φ`), with `φ` answering
predecessors. Then the branch it selects is a branch whose assumptions it meets,
and the only one; and if `φ` gives disp's answer and cost on that branch's
calls, disp's evaluator runs on the filled inputs to the branch's result, filled,
at the branch's count plus what disp charges for its calls. -/
theorem runSR_complete_fill {ty : V → Bool} {fuel d : Nat} {a b : NTree V}
    {T : SDec V (Res V)} (h : runSR ty fuel d [] a b = some T) {σ : V → Tree}
    {φ : Tree → Tree → Tree × Nat} (hφ : PredOK φ) (hT : T.Typed σ φ) :
    T.select σ φ ∈ T.paths ∧ SatN σ φ (T.select σ φ).1 ∧
      (∀ p ∈ T.paths, SatN σ φ p.1 → p = T.select σ φ) ∧
      (Answers σ φ (T.select σ φ).2.2.2 →
        EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ (T.select σ φ).2.1)
          ((T.select σ φ).2.2.1 + charges σ φ (T.select σ φ).2.2.2)) := by
  have hm := SDec.select_mem σ φ T
  have hs := SDec.select_sat hφ T hT
  refine ⟨hm, hs, fun p hp hp' => SDec.eq_select_of_sat T p hp hp', fun hA => ?_⟩
  have := runSR_sound ty fuel d [] a b T h _ hm
  rw [List.nil_append] at this
  exact this.fill σ φ hA hs

/-- **Coverage and uniqueness for typed answers.** If the holes `ty` marks are
functions to naturals (on every argument), and `φ` answers predecessors, every
filling meets the assumptions of exactly one branch, and runs as that branch
whenever its calls answer. -/
theorem runSR_complete_fill_typed {ty : V → Bool} {fuel d : Nat} {a b : NTree V}
    {T : SDec V (Res V)} (h : runSR ty fuel d [] a b = some T) {σ : V → Tree}
    {φ : Tree → Tree → Tree × Nat} (hφ : PredOK φ) (hty : TypedAns ty σ φ) :
    T.select σ φ ∈ T.paths ∧ SatN σ φ (T.select σ φ).1 ∧
      (∀ p ∈ T.paths, SatN σ φ p.1 → p = T.select σ φ) ∧
      (Answers σ φ (T.select σ φ).2.2.2 →
        EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ (T.select σ φ).2.1)
          ((T.select σ φ).2.2.1 + charges σ φ (T.select σ φ).2.2.2)) :=
  runSR_complete_fill h hφ
    (SDec.typed_of_wt hty hφ T [] (runSR_wt h) (fun _ h => nomatch h) (fun _ h => nomatch h))

end SplitWalker

/-! ## Examples -/

open Expr in
/-- `λh. (h △) △ △`, the call made through `callT`: applies the answer of `h △`
to `△` twice, reading its shape and then its predecessor's. -/
def ansPeel2T : Tree :=
  lam ρ0 (.app (.app (.app (.app (.const callT) (.var none)) (.const .leaf)) (.const .leaf))
    (.const .leaf))

/-- **`λh. △ (h △) △ △`, split at the answer of a call.** `ktestT` puts the answer
of `h △` at the head of a fork that is applied, so the K-discard tests it. The
sealed walker refuses it, the K-discard walker of `SealingK` refuses it, and so
does the walker under assumptions when `h` is not marked as a function to
naturals. Marked, it splits the answer `h △` (`hLeaf`) once: on `zero` the
result is `△` at count 8, on a successor it is `△` at count 9, each with the one
call `h △`, made as the second branch of an S step. -/
theorem ktestT_split :
    runN 300 (ofTree ktestT : NTree Unit) (.hole ()) = none ∧
    walkA 300 (NTree.ofTree ktestT : NTree Unit) (.hole ()) = none ∧
    runSR (fun _ => false) 300 4 [] (ofTree ktestT : NTree Unit) (.hole ()) = none ∧
    runSR (fun _ => true) 300 4 [] (ofTree ktestT : NTree Unit) (.hole ()) = some
      (.split hLeaf (.done (.leaf, 8, [⟨.hole (), .leaf, true⟩]))
        (.done (.leaf, 9, [⟨.hole (), .leaf, true⟩]))) := by
  decide

/-- **`λh. △ (h △) △ △` is `zero` whenever the answer of `h △` is `zero` or a
successor**, which is what the split reads: if disp's evaluator answers `h △`
with `r` at cost `m`, and `r` is `△` or `△ △ n` for some `n`, it answers
`ktestT h` with `△`, at cost `8 + kc h m` when `r` is `△` and `9 + kc h m`
otherwise. -/
theorem ktestT_zero_of_head {h r : Tree} {m : Nat} (hr : EvalDisp h .leaf r m)
    (hn : r = .leaf ∨ ∃ n, r = .fork .leaf n) :
    EvalDisp ktestT h .leaf ((if r = .leaf then 8 else 9) + kc h m) := by
  have e : dispAns h .leaf = (r, m) := dispAns_truthful _ _ _ _ hr
  have hA : Answers (fun _ => h) dispAns [(⟨.hole (), .leaf, true⟩ : Call Unit)] := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact dispAns_truthful.answer hr
  have hsound := runSR_sound _ _ _ _ _ _ _ ktestT_split.2.2.2
  rcases hn with rfl | ⟨n, rfl⟩
  · have hrun := hsound ([⟨hLeaf, true⟩], (.leaf, 8, [⟨.hole (), .leaf, true⟩])) (by decide)
    have hS : SatN (fun _ => h) dispAns ([] ++ [(⟨hLeaf, true⟩ : NAssm Unit)]) := by
      intro A hA'
      simp only [List.nil_append, List.mem_singleton] at hA'
      subst hA'
      exact holds_zero.mpr (by simp [hLeaf, NTree.fill, e])
    have := hrun.fill (fun _ => h) dispAns hA hS
    simpa [NTree.fill_ofTree, NTree.fill, charges, charge, e] using this
  · have hrun := hsound ([⟨hLeaf, false⟩], (.leaf, 9, [⟨.hole (), .leaf, true⟩])) (by decide)
    have hS : SatN (fun _ => h) dispAns ([] ++ [(⟨hLeaf, false⟩ : NAssm Unit)]) := by
      intro A hA'
      simp only [List.nil_append, List.mem_singleton] at hA'
      subst hA'
      exact holds_succ dispAns_truthful.predOK (n := n) (by simp [hLeaf, NTree.fill, e])
    have := hrun.fill (fun _ => h) dispAns hA hS
    simpa [NTree.fill_ofTree, NTree.fill, charges, charge, e] using this

/-- **So `λh. △ (h △) △ △` is `zero` for every `h : Nat → Nat`**, in the exact
sense the split needs: for every `h` whose answer on `△` is a natural. -/
theorem ktestT_zero {h r : Tree} {m : Nat} (hr : EvalDisp h .leaf r m) (hn : IsNat r) :
    EvalDisp ktestT h .leaf ((if r = .leaf then 8 else 9) + kc h m) :=
  ktestT_zero_of_head hr (by cases hn with
    | zero => exact .inl rfl
    | succ _ => exact .inr ⟨_, rfl⟩)

/-- The same through the general theorem: for `h` a function to naturals (on
every argument), the filling meets exactly one branch's assumptions and runs as
that branch. -/
theorem ktestT_typed {h : Tree} (hty : ∀ t, IsNat (dispAns h t).1)
    (hc : ∃ r m, EvalDisp h .leaf r m) :
    ∃ k, EvalDisp ktestT h .leaf k := by
  obtain ⟨hm, _, _, hrun⟩ := runSR_complete_fill_typed ktestT_split.2.2.2
    (σ := fun _ => h) dispAns_truthful.predOK (fun _ _ t => hty t)
  obtain ⟨r, m, hr⟩ := hc
  have hA : ∀ p ∈ (SDec.split hLeaf (.done ((.leaf : NTree Unit), 8, [⟨.hole (), .leaf, true⟩]))
      (.done (.leaf, 9, [⟨.hole (), .leaf, true⟩]))).paths,
      Answers (fun _ => h) dispAns p.2.2.2 ∧ p.2.1 = .leaf := by
    intro p hp
    simp only [SDec.paths, List.map, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨fun c hc => ?_, rfl⟩ <;>
      simp only [List.mem_singleton] at hc <;> subst hc <;> exact dispAns_truthful.answer hr
  obtain ⟨hA1, hA2⟩ := hA _ hm
  have := hrun hA1
  rw [hA2] at this
  simp only [NTree.fill_ofTree, NTree.fill] at this
  exact ⟨_, this⟩

/-- **Splitting goes as deep as the run reads.** `λh. (h △) △ △` splits the
answer of `h △`, and on a successor its predecessor, written as the answer of
applying it to `△`: on `0` the result is `1`, on `1` it is `stem △`, and on
`n + 2` it is `n`, the predecessor's predecessor. The walker does not split what
the run does not read: `λh. △ (h △) (h △)` gives one branch, as under `runN`. -/
theorem ansPeel2T_split :
    runSR (fun _ => true) 300 5 [] (ofTree ansPeel2T : NTree Unit) (.hole ()) = some
      (.split hLeaf (.done (.fork .leaf .leaf, 7, [⟨.hole (), .leaf, true⟩]))
        (.split (.app hLeaf .leaf) (.done (.stem .leaf, 7, [⟨.hole (), .leaf, true⟩]))
          (.done (.app (.app hLeaf .leaf) .leaf, 7, [⟨.hole (), .leaf, true⟩])))) ∧
    runSR (fun _ => true) 300 4 [] (ofTree twiceFork : NTree Unit) (.hole ()) = some
      (.done (.fork hLeaf hLeaf, 12, [⟨.hole (), .leaf, true⟩, ⟨.hole (), .leaf, true⟩])) :=
  ⟨by decide, by decide⟩

end Tree
end TreeCalculus

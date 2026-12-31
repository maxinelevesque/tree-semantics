/-
# Sealing for hypotheses of function type

`Tree.EvalH` never applies a sealed hypothesis, so its free theorem
(`Tree.sealed_free_theorem`) covers only functions that pass their hypothesis
around as data. Here a hypothesis may be called. Applying a hole, or the
answer of an earlier call, to a value gives a new neutral `app f a`; a
neutral may be copied and built into data, and called again, but no rule
triages on it, puts it at the head of a function, or asks whether a value
that is a neutral or has one at its head is a constant function.

disp's two shortcuts meet neutrals as follows. The K-literal shortcut for the
first branch of an S step never sees one: a neutral first branch answers a
neutral, and the K-discard refuses to test it. The C fast-path for the second
branch does: a call made there (`EvalN.sn`) is recorded with `sb = true`, and
disp charges nothing for it when the hypothesis is written as a constant
function (`cfast_charges`). Every other call is charged its own cost. So a
run's cost is its sealed count plus what disp charges for its calls
(`NTree.charges`).

One consequence for programs: a plainly compiled call `h a` is an S step whose
first branch returns `h` itself, and the K-discard tests `h`. The walker
refuses it, and must, since disp's count then depends on more than the call's
answer and cost (`plain_kdiscard_inspects`). Calls go through
`callT = S (K I)`, which puts `h` in the second branch.

* `NTree`, `Call`, `NTree.fill`     trees with holes and call answers; the calls a run makes;
                                    filling holes by `σ` and answering calls by `φ`
* `EvalN`                           disp's evaluation and count on such trees, with its calls
* `EvalN.fill`                      **one sealed run stands for every run whose calls answer**:
                                    the filled run has the filled result, at the sealed count
                                    plus what disp charges for the calls
* `EvalN.answers_of_run`, `EvalN.fill_iff`   disp's evaluator finishes on the filled inputs
                                    exactly when every call the run makes finishes
* `EvalH.toN`, `EvalH.fill_viaN`    a run of `EvalH` is a run with no calls, and `EvalH.fill`
                                    is the special case
* `EvalN.free`, `EvalN.free_fo`     **parametricity for hypotheses of function type**: holes
                                    filled by related functions give answers related by the
                                    skeleton relation `SkN G S` (`G` at holes, `S` at call answers)
* `sealedFn_free_theorem`, `sealedFn_related`, `sealedFn_related_fo`   the same for a closed
                                    function on one hypothesis, in relational Löb's terms
* `runN`, `runN_sound`              **the walker as a function**, sound
* `twiceFork_sealed`, `twiceFork_cost`   `λh. △ (h △) (h △)`, found by the walker, and its exact
                                    cost `12 + 2 · kc g m` for every hypothesis `g`
* `walker_refuses`                  triage, and the K-discard, on a neutral are still refused
* `plain_kdiscard_inspects`, `cfast_charges`   why the K-discard on a hypothesis is refused,
                                    and why the C fast-path needs the flag `sb`

Not proved here. The walker refuses the K-discard on a neutral, so plainly
compiled programs that call a variable stay outside these theorems; the rule
that branches on whether the tested value is a constant function (skipping the
second branch, its count and its calls) is `Tree.EvalA`, in `SealingK`. The free theorems ask
that `G`-related hypotheses (and `S`-related answers, when the run calls an
answer) be functions from all of `SkN G S` to `S`, not only on the arguments
the run passes. There is no completeness: nothing says a sealed run exists, or
that `runN` finds one, for a function that never inspects its hypothesis.
Whether disp's own walker refuses at the same places is not checked.
-/
import TreeCalculus.Sealing

namespace TreeCalculus
namespace Tree

/-- Trees with holes and neutral applications. `app f a` stands for the
answer of a call of the neutral `f` (a hole, or itself such an answer) on `a`. -/
inductive NTree (V : Type) where
  | leaf : NTree V
  | stem : NTree V → NTree V
  | fork : NTree V → NTree V → NTree V
  | hole : V → NTree V
  | app : NTree V → NTree V → NTree V
  deriving DecidableEq, Repr

/-- A call of a neutral made by a sealed run: the neutral, its argument, and
whether disp makes it as the second branch of an S step, where its C fast-path
charges nothing for a function written as a constant function. -/
structure Call (V : Type) where
  fn : NTree V
  arg : NTree V
  sb : Bool
  deriving DecidableEq, Repr

namespace NTree
variable {V : Type}

/-- A hole or the answer of a call: a value nothing may inspect. -/
def isNeu : NTree V → Bool
  | hole _ => true
  | app _ _ => true
  | _ => false

/-- Fill the holes by `σ`, and answer each call by `φ`, which returns the
answer and its cost in disp's count. -/
def fill (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) : NTree V → Tree
  | leaf => .leaf
  | stem u => .stem (fill σ φ u)
  | fork u v => .fork (fill σ φ u) (fill σ φ v)
  | hole x => σ x
  | app f a => (φ (fill σ φ f) (fill σ φ a)).1

/-- A tree with holes as a tree with holes and neutrals. -/
def ofH : HTree V → NTree V
  | .leaf => leaf
  | .stem u => stem (ofH u)
  | .fork u v => fork (ofH u) (ofH v)
  | .hole x => hole x

/-- A tree as a tree with no holes. -/
def ofTree (t : Tree) : NTree V := ofH (HTree.ofTree t)

theorem fill_ofH (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) :
    ∀ t : HTree V, fill σ φ (ofH t) = HTree.fill σ t
  | .leaf => rfl
  | .stem u => by simp [fill, ofH, HTree.fill, fill_ofH σ φ u]
  | .fork u v => by simp [fill, ofH, HTree.fill, fill_ofH σ φ u, fill_ofH σ φ v]
  | .hole _ => rfl

theorem fill_ofTree (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (t : Tree) :
    fill σ φ (ofTree t : NTree V) = t := by
  rw [ofTree, fill_ofH, HTree.fill_ofTree]

/-- Certainly not a constant function `△ △ w`, whatever fills the holes and
whatever the calls answer. -/
def notKb : NTree V → Bool
  | leaf => true
  | stem _ => true
  | fork leaf _ => false
  | fork (hole _) _ => false
  | fork (app _ _) _ => false
  | fork _ _ => true
  | hole _ => false
  | app _ _ => false

abbrev NotK (t : NTree V) : Prop := notKb t = true

theorem NotK.fill {t : NTree V} (h : NotK t) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) :
    ∀ w, fill σ φ t ≠ .fork .leaf w := by
  intro w e
  match t, h, e with
  | leaf, _, e => cases e
  | stem _, _, e => cases e
  | fork (stem _) _, _, e => cases e
  | fork (fork _ _) _, _, e => cases e

theorem NotK.not_neu {t : NTree V} (h : NotK t) : isNeu t = false := by
  match t, h with
  | leaf, _ | stem _, _ | fork _ _, _ => rfl

/-- Written as a constant function `△ △ w`. -/
def isKN : NTree V → Bool
  | fork leaf _ => true
  | _ => false

def kcN (x : NTree V) (n : Nat) : Nat := if isKN x then 0 else n

/-- What disp charges for a call, given `φ`: the cost `φ` reports, or `kc` of
it for a call made as the second branch of an S step. -/
def charge (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (c : Call V) : Nat :=
  if c.sb then kc (fill σ φ c.fn) (φ (fill σ φ c.fn) (fill σ φ c.arg)).2
  else (φ (fill σ φ c.fn) (fill σ φ c.arg)).2

/-- What disp charges for a list of calls. -/
def charges (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (cs : List (Call V)) : Nat :=
  (cs.map (charge σ φ)).sum

theorem charges_nil (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) :
    charges σ φ ([] : List (Call V)) = 0 := rfl

theorem charges_cons (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (c : Call V)
    (cs : List (Call V)) : charges σ φ (c :: cs) = charge σ φ c + charges σ φ cs := by
  simp [charges]

theorem charges_append (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (cs ds : List (Call V)) :
    charges σ φ (cs ++ ds) = charges σ φ cs + charges σ φ ds := by
  simp [charges, List.sum_append]

/-- `φ` gives the answer and cost of disp's evaluator on every call in `cs`. -/
def Answers (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (cs : List (Call V)) : Prop :=
  ∀ c ∈ cs, EvalDisp (fill σ φ c.fn) (fill σ φ c.arg)
    (φ (fill σ φ c.fn) (fill σ φ c.arg)).1 (φ (fill σ φ c.fn) (fill σ φ c.arg)).2

end NTree

open NTree

/-- disp's evaluation with its step count on trees with holes and neutrals,
collecting the calls of neutrals it makes, in disp's order. A neutral may be
applied (`app`), copied and built into data; no rule triages on a neutral, has
a neutral at the head of the function, or asks whether a value with a neutral
at its head is a constant function. -/
inductive EvalN {V : Type} : NTree V → NTree V → NTree V → Nat → List (Call V) → Prop where
  | leaf (z) : EvalN .leaf z (.stem z) 0 []
  | stem (u z) : EvalN (.stem u) z (.fork u z) 0 []
  | k (y z) : EvalN (.fork .leaf y) z y 1 []
  | sk {x y z w n cs} : EvalN x z (.fork .leaf w) n cs →
      EvalN (.fork (.stem x) y) z w (kcN x n + 1) cs
  | s {x y z xz yz r n1 n2 n3 cs1 cs2 cs3} : EvalN x z xz n1 cs1 → NotK xz →
      isNeu y = false → EvalN y z yz n2 cs2 → EvalN xz yz r n3 cs3 →
      EvalN (.fork (.stem x) y) z r (kcN x n1 + kcN y n2 + n3 + 1) (cs1 ++ cs2 ++ cs3)
  | sn {x y z xz r n1 n3 cs1 cs3} : EvalN x z xz n1 cs1 → NotK xz →
      isNeu y = true → EvalN xz (.app y z) r n3 cs3 →
      EvalN (.fork (.stem x) y) z r (kcN x n1 + n3 + 1) (cs1 ++ ⟨y, z, true⟩ :: cs3)
  | tleaf (w x y) : EvalN (.fork (.fork w x) y) .leaf w 1 []
  | tstem {w x y u r n cs} : EvalN x u r n cs →
      EvalN (.fork (.fork w x) y) (.stem u) r (n + 1) cs
  | tfork {w x y u v yu r n1 n2 cs1 cs2} :
      EvalN y u yu n1 cs1 → EvalN yu v r n2 cs2 →
      EvalN (.fork (.fork w x) y) (.fork u v) r (n1 + n2 + 1) (cs1 ++ cs2)
  | app {f a} : isNeu f = true → EvalN f a (.app f a) 0 [⟨f, a, false⟩]

namespace EvalN
variable {V : Type}

/-- A function written as a constant function makes no calls. -/
theorem nil_of_isKN {x z r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN x z r n cs)
    (hk : isKN x = true) : cs = [] := by
  cases h with
  | app hf => cases x <;> simp_all [isKN, isNeu]
  | _ => simp_all [isKN]

/-- A function with a result that is not neutral is not neutral. -/
theorem not_neu_of_res {x z r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN x z r n cs)
    (hr : isNeu r = false) : isNeu x = false := by
  cases h <;> simp_all [isNeu]

/-- A function whose result is not neutral is written as a constant function
exactly when its filling is. -/
theorem kc_fill {x z r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN x z r n cs)
    (hx : isNeu x = false) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (m : Nat) :
    kc (NTree.fill σ φ x) m = kcN x m := by
  cases h <;> simp_all [kc, kcN, isKLit, isKN, NTree.fill, isNeu]

/-- What disp charges for applying `x`: the sealed count and the calls. -/
theorem kc_fill_charges {x z r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN x z r n cs)
    (hx : isNeu x = false) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) :
    kc (NTree.fill σ φ x) (n + charges σ φ cs) = kcN x n + charges σ φ cs := by
  rw [h.kc_fill hx σ φ]
  unfold kcN
  split
  · rw [h.nil_of_isKN (by assumption)]; rfl
  · rfl

theorem answers_append {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {cs ds : List (Call V)}
    (h : Answers σ φ (cs ++ ds)) : Answers σ φ cs ∧ Answers σ φ ds :=
  ⟨fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩

/-- **One sealed run stands for every run whose calls answer.** If disp's
evaluation runs on trees with holes and neutrals from `a` and `b` to `r` at
sealed count `n`, making the calls `cs`, then for every filling `σ` of the holes
and every `φ` that gives disp's answer and cost on each call in `cs`, disp's
evaluator runs on the filled inputs to the filled result, at cost `n` plus
what disp charges for the calls. -/
theorem fill {a b r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN a b r n cs)
    (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (hφ : Answers σ φ cs) :
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r) (n + charges σ φ cs) := by
  induction h with
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | @sk x y z w n cs h1 ih =>
    have := EvalDisp.sk (y := NTree.fill σ φ y) (ih hφ)
    rw [h1.kc_fill_charges (h1.not_neu_of_res rfl) σ φ] at this
    simp only [NTree.fill]
    rw [show kcN x n + 1 + charges σ φ cs = kcN x n + charges σ φ cs + 1 by omega]
    exact this
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 h1 hne hy h2 _ ih1 ih2 ih3 =>
    obtain ⟨h12, h3⟩ := answers_append hφ
    obtain ⟨hφ1, hφ2⟩ := answers_append h12
    have := EvalDisp.s (ih1 hφ1) (hne.fill σ φ) (ih2 hφ2) (ih3 h3)
    rw [h1.kc_fill_charges (h1.not_neu_of_res hne.not_neu) σ φ, h2.kc_fill_charges hy σ φ] at this
    simp only [NTree.fill]
    rw [charges_append, charges_append]
    rw [show kcN x n1 + kcN y n2 + n3 + 1 + (charges σ φ cs1 + charges σ φ cs2 + charges σ φ cs3)
      = kcN x n1 + charges σ φ cs1 + (kcN y n2 + charges σ φ cs2) + (n3 + charges σ φ cs3) + 1
      by omega]
    exact this
  | @sn x y z xz r n1 n3 cs1 cs3 h1 hne hy _ ih1 ih3 =>
    obtain ⟨hφ1, hφ3⟩ := answers_append hφ
    have hc := hφ3 _ (List.mem_cons_self ..)
    have hφ3' : Answers σ φ cs3 := fun c hc => hφ3 c (List.mem_cons_of_mem _ hc)
    have := EvalDisp.s (ih1 hφ1) (hne.fill σ φ) hc (ih3 hφ3')
    rw [h1.kc_fill_charges (h1.not_neu_of_res hne.not_neu) σ φ] at this
    simp only [NTree.fill]
    rw [charges_append, charges_cons]
    simp only [charge, ite_true]
    rw [show kcN x n1 + n3 + 1 + (charges σ φ cs1 +
        (kc (NTree.fill σ φ y) (φ (NTree.fill σ φ y) (NTree.fill σ φ z)).2 + charges σ φ cs3))
      = kcN x n1 + charges σ φ cs1 +
        kc (NTree.fill σ φ y) (φ (NTree.fill σ φ y) (NTree.fill σ φ z)).2 +
        (n3 + charges σ φ cs3) + 1 by omega]
    exact this
  | tleaf w x y => exact .tleaf _ _ _
  | @tstem w x y u r n cs _ ih =>
    simp only [NTree.fill]
    rw [show n + 1 + charges σ φ cs = n + charges σ φ cs + 1 by omega]
    exact .tstem (ih hφ)
  | @tfork w x y u v yu r n1 n2 cs1 cs2 _ _ ih1 ih2 =>
    obtain ⟨hφ1, hφ2⟩ := answers_append hφ
    simp only [NTree.fill]
    rw [charges_append,
      show n1 + n2 + 1 + (charges σ φ cs1 + charges σ φ cs2)
        = n1 + charges σ φ cs1 + (n2 + charges σ φ cs2) + 1 by omega]
    exact .tfork (ih1 hφ1) (ih2 hφ2)
  | @app f a _ =>
    have hc := hφ _ (List.mem_singleton_self _)
    simp only [NTree.fill, charges_cons, charges_nil, charge]
    simpa using hc

/-! ### Runs that never apply a hole -/

theorem notKb_ofH : ∀ t : HTree V, notKb (ofH t) = HTree.notKb t
  | .leaf => rfl
  | .stem _ => rfl
  | .fork .leaf _ => rfl
  | .fork (.stem _) _ => rfl
  | .fork (.fork _ _) _ => rfl
  | .fork (.hole _) _ => rfl
  | .hole _ => rfl

theorem kcN_ofH (t : HTree V) (n : Nat) : kcN (ofH t) n = HTree.kcH t n := by
  match t with
  | .leaf | .stem _ | .fork .leaf _ | .fork (.stem _) _ | .fork (.fork _ _) _
  | .fork (.hole _) _ | .hole _ => rfl

theorem _root_.TreeCalculus.Tree.EvalH.not_neu_ofH {x z r : HTree V} {n : Nat}
    (h : EvalH x z r n) : isNeu (ofH x) = false := by
  cases h <;> rfl

/-- **The old sealed runs are runs of the new relation** that make no calls. -/
theorem _root_.TreeCalculus.Tree.EvalH.toN {a b r : HTree V} {n : Nat} (h : EvalH a b r n) :
    EvalN (ofH a) (ofH b) (ofH r) n [] := by
  induction h with
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | @sk x y z w n _ ih =>
    have := EvalN.sk (y := ofH y) ih
    rwa [kcN_ofH] at this
  | @s x y z xz yz r n1 n2 n3 _ hne h2 _ ih1 ih2 ih3 =>
    have := EvalN.s ih1 (by rw [NotK, notKb_ofH]; exact hne) h2.not_neu_ofH ih2 ih3
    rwa [kcN_ofH, kcN_ofH] at this
  | tleaf w x y => exact .tleaf _ _ _
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- `EvalH.fill` again, as the special case of `EvalN.fill` with no calls. -/
theorem _root_.TreeCalculus.Tree.EvalH.fill_viaN {a b r : HTree V} {n : Nat} (h : EvalH a b r n)
    (σ : V → Tree) : EvalDisp (HTree.fill σ a) (HTree.fill σ b) (HTree.fill σ r) n := by
  have := h.toN.fill σ (fun _ _ => (.leaf, 0)) (fun _ hc => nomatch hc)
  simpa [fill_ofH, charges_nil] using this

end EvalN

/-! ### Calls terminate when the filled run does -/

/-- `φ` answers every call that disp's evaluator answers, with its answer and cost. -/
def Truthful (φ : Tree → Tree → Tree × Nat) : Prop :=
  ∀ f a r m, EvalDisp f a r m → φ f a = (r, m)

/-- disp's own answers, chosen classically. -/
noncomputable def dispAns (f a : Tree) : Tree × Nat := by
  classical
  exact if h : ∃ p : Tree × Nat, EvalDisp f a p.1 p.2 then Classical.choose h else (.leaf, 0)

theorem dispAns_truthful : Truthful dispAns := by
  intro f a r m h
  have hex : ∃ p : Tree × Nat, EvalDisp f a p.1 p.2 := ⟨(r, m), h⟩
  have hs := Classical.choose_spec hex
  have e : dispAns f a = Classical.choose hex := by
    simp only [dispAns]
    split
    · rfl
    · exact absurd hex ‹_›
  obtain ⟨e1, e2⟩ := hs.det h
  rw [e]
  exact Prod.ext e1 e2

theorem Truthful.answer {φ : Tree → Tree → Tree × Nat} (hφ : Truthful φ) {f a r : Tree} {m : Nat}
    (h : EvalDisp f a r m) : EvalDisp f a (φ f a).1 (φ f a).2 := by
  rw [hφ f a r m h]; exact h

namespace EvalN
variable {V : Type}

theorem answers_cons {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {c : Call V}
    {cs : List (Call V)} (h1 : EvalDisp (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg)
      (φ (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg)).1
      (φ (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg)).2)
    (h2 : Answers σ φ cs) : Answers σ φ (c :: cs) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact h1
  · exact h2 d hd

theorem answers_append' {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {cs ds : List (Call V)}
    (h1 : Answers σ φ cs) (h2 : Answers σ φ ds) : Answers σ φ (cs ++ ds) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 c hc
  · exact h2 c hc

/-- **Calls terminate when the filled run does.** If disp's evaluator finishes
on the filled inputs, every call the sealed run makes finishes too, so a
truthful `φ` answers them all. -/
theorem answers_of_run {a b r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN a b r n cs)
    {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} (hφ : Truthful φ) {r' : Tree} {m' : Nat}
    (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m') : Answers σ φ cs := by
  induction h generalizing r' m' with
  | leaf z => exact fun _ hc => nomatch hc
  | stem u z => exact fun _ hc => nomatch hc
  | k y z => exact fun _ hc => nomatch hc
  | tleaf w x y => exact fun _ hc => nomatch hc
  | sk _ ih =>
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1 => exact ih h1
    | s h1 _ _ _ => exact ih h1
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 h1 hne _ h2 _ ih1 ih2 ih3 =>
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1' =>
      have a1 := ih1 h1'
      exact absurd ((h1.fill σ φ a1).det h1').1 (hne.fill σ φ _)
    | s h1' _ h2' h3' =>
      have a1 := ih1 h1'
      have a2 := ih2 h2'
      obtain ⟨e1, _⟩ := (h1.fill σ φ a1).det h1'
      obtain ⟨e2, _⟩ := (h2.fill σ φ a2).det h2'
      subst e1 e2
      exact answers_append' (answers_append' a1 a2) (ih3 h3')
  | @sn x y z xz r n1 n3 cs1 cs3 h1 hne _ _ ih1 ih3 =>
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1' =>
      have a1 := ih1 h1'
      exact absurd ((h1.fill σ φ a1).det h1').1 (hne.fill σ φ _)
    | s h1' _ h2' h3' =>
      have a1 := ih1 h1'
      obtain ⟨e1, _⟩ := (h1.fill σ φ a1).det h1'
      subst e1
      have e2 : NTree.fill σ φ (.app y z) = _ := congrArg Prod.fst (hφ _ _ _ _ h2')
      simp only at e2
      rw [← e2] at h3'
      exact answers_append' a1 (answers_cons (hφ.answer h2') (ih3 h3'))
  | tstem _ ih =>
    simp only [NTree.fill] at hr
    cases hr with
    | tstem h1 => exact ih h1
  | @tfork w x y u v yu r n1 n2 cs1 cs2 h1 _ ih1 ih2 =>
    simp only [NTree.fill] at hr
    cases hr with
    | tfork h1' h2' =>
      have a1 := ih1 h1'
      obtain ⟨e1, _⟩ := (h1.fill σ φ a1).det h1'
      subst e1
      exact answers_append' a1 (ih2 h2')
  | app _ => exact answers_cons (hφ.answer hr) (fun _ hc => nomatch hc)

/-- **One sealed run stands for every terminating run.** For a truthful `φ`
(disp's own answers, say), disp's evaluator finishes on the filled inputs
exactly when every call the sealed run makes finishes. -/
theorem fill_iff {a b r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN a b r n cs)
    (σ : V → Tree) {φ : Tree → Tree → Tree × Nat} (hφ : Truthful φ) :
    (∃ r' m', EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m') ↔
      (∀ c ∈ cs, ∃ r' m', EvalDisp (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg) r' m') := by
  constructor
  · rintro ⟨r', m', hr⟩ c hc
    exact ⟨_, _, h.answers_of_run hφ hr c hc⟩
  · intro hc
    exact ⟨_, _, h.fill σ φ fun c h' => by
      obtain ⟨r', m', e⟩ := hc c h'
      exact hφ.answer e⟩

end EvalN

/-! ## Parametricity for hypotheses of function type -/

namespace NTree
variable {V : Type}

/-- Every call answer `app f a` written in `t` satisfies `P f a`. -/
def AppsIn (P : NTree V → NTree V → Prop) : NTree V → Prop
  | leaf => True
  | stem u => AppsIn P u
  | fork u v => AppsIn P u ∧ AppsIn P v
  | hole _ => True
  | app f a => P f a ∧ AppsIn P f ∧ AppsIn P a

theorem appsIn_ofH (P : NTree V → NTree V → Prop) : ∀ t : HTree V, AppsIn P (ofH t)
  | .leaf => trivial
  | .stem u => appsIn_ofH P u
  | .fork u v => ⟨appsIn_ofH P u, appsIn_ofH P v⟩
  | .hole _ => trivial

/-- A call of a function satisfying `Q` (a neutral, or a hole) that disp's
evaluator answers under `σ` and `φ`. -/
def Called (Q : NTree V → Prop) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat)
    (f a : NTree V) : Prop :=
  Q f ∧ ∃ r m, EvalDisp (fill σ φ f) (fill σ φ a) r m

/-- How the two fillings of a neutral are related: by `G` at a hole, by `S` at
the answer of a call. -/
def NeuRel (G S : Tree → Tree → Prop) : NTree V → Tree → Tree → Prop
  | hole _ => G
  | app _ _ => S
  | _ => fun _ _ => True

end NTree

namespace EvalN
variable {V : Type}

/-- Every call is a call of a neutral. -/
theorem calls_neu {a b r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN a b r n cs) :
    ∀ c ∈ cs, isNeu c.fn = true := by
  induction h with
  | leaf | stem | k | tleaf => intro _ hc; nomatch hc
  | sk _ ih => exact ih
  | s _ _ _ _ _ ih1 ih2 ih3 =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ih1 c hc
      · exact ih2 c hc
    · exact ih3 c hc
  | sn _ _ hy _ ih1 ih3 =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih1 c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hy
      · exact ih3 c hc
  | tstem _ ih => exact ih
  | tfork _ _ ih1 ih2 =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih1 c hc
    · exact ih2 c hc
  | app hf => intro c hc; rcases List.mem_singleton.mp hc with rfl; exact hf

/-- A run builds its result and its calls from its inputs and the answers of
its calls. -/
theorem appsIn {P : NTree V → NTree V → Prop} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalN a b r n cs) (ha : AppsIn P a) (hb : AppsIn P b) (hc : ∀ c ∈ cs, P c.fn c.arg) :
    AppsIn P r ∧ ∀ c ∈ cs, AppsIn P c.fn ∧ AppsIn P c.arg := by
  induction h with
  | leaf z => exact ⟨hb, fun _ h => nomatch h⟩
  | stem u z => exact ⟨⟨ha, hb⟩, fun _ h => nomatch h⟩
  | k y z => exact ⟨ha.2, fun _ h => nomatch h⟩
  | tleaf w x y => exact ⟨ha.1.1, fun _ h => nomatch h⟩
  | sk _ ih =>
    obtain ⟨r1, c1⟩ := ih ha.1 hb hc
    exact ⟨r1.2, c1⟩
  | s _ _ _ _ _ ih1 ih2 ih3 =>
    have hc1 := fun c h => hc c (List.mem_append_left _ (List.mem_append_left _ h))
    have hc2 := fun c h => hc c (List.mem_append_left _ (List.mem_append_right _ h))
    have hc3 := fun c h => hc c (List.mem_append_right _ h)
    obtain ⟨r1, c1⟩ := ih1 ha.1 hb hc1
    obtain ⟨r2, c2⟩ := ih2 ha.2 hb hc2
    obtain ⟨r3, c3⟩ := ih3 r1 r2 hc3
    refine ⟨r3, fun c h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact c1 c h
      · exact c2 c h
    · exact c3 c h
  | @sn x y z xz r n1 n3 cs1 cs3 _ _ _ _ ih1 ih3 =>
    have hc1 := fun c h => hc c (List.mem_append_left _ h)
    have hcy : P y z := hc ⟨y, z, true⟩ (List.mem_append_right _ (List.mem_cons_self ..))
    have hc3 := fun c h => hc c (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    obtain ⟨r1, c1⟩ := ih1 ha.1 hb hc1
    obtain ⟨r3, c3⟩ := ih3 r1 ⟨hcy, ha.2, hb⟩ hc3
    refine ⟨r3, fun c h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact c1 c h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨ha.2, hb⟩
      · exact c3 c h
  | tstem _ ih => exact ih ha.1.2 hb hc
  | tfork _ _ ih1 ih2 =>
    have hc1 := fun c h => hc c (List.mem_append_left _ h)
    have hc2 := fun c h => hc c (List.mem_append_right _ h)
    obtain ⟨r1, c1⟩ := ih1 ha.2 hb.1 hc1
    obtain ⟨r2, c2⟩ := ih2 r1 hb.2 hc2
    refine ⟨r2, fun c h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact c1 c h
    · exact c2 c h
  | app _ =>
    refine ⟨⟨hc _ (List.mem_singleton_self _), ha, hb⟩, fun c h => ?_⟩
    rcases List.mem_singleton.mp h with rfl
    exact ⟨ha, hb⟩

end EvalN

/-- The skeleton relation of `G` extended by `S`: the same tree shape, with
`G`-related trees where the skeleton has a hole and `S`-related trees where it
has the answer of a call. -/
inductive SkN (G S : Tree → Tree → Prop) : Tree → Tree → Prop where
  | leaf : SkN G S .leaf .leaf
  | stem {u u'} : SkN G S u u' → SkN G S (.stem u) (.stem u')
  | fork {u u' v v'} : SkN G S u u' → SkN G S v v' → SkN G S (.fork u v) (.fork u' v')
  | hyp {a a'} : G a a' → SkN G S a a'
  | ans {a a'} : S a a' → SkN G S a a'

/-- Functions from `P` to `S`, without indices: whenever the first returns on
an argument, the second returns on every related argument, with a related
result. -/
def FunRel (P S : Tree → Tree → Prop) (g g' : Tree) : Prop :=
  ∀ a a', P a a' → ∀ r m, EvalDisp g a r m → ∃ r' m', EvalDisp g' a' r' m' ∧ S r r'

/-- Relational Löb's relation between index-free relations, at every index,
gives `FunRel`. -/
theorem funRel_of_arr {P S : Tree → Tree → Prop} {g g' : Tree}
    (h : ∀ k, ((SRel.ofRel P).arr (SRel.ofRel S)).R k g g') : FunRel P S g g' := by
  intro a a' hp r m hm
  obtain ⟨r', hr', hs⟩ := arr_ofRel_iff.mp h a a' hp r hm.evalD
  obtain ⟨m', hm'⟩ := hr'.disp
  exact ⟨r', m', hm', hs⟩


open NTree in
/-- Filling one skeleton two ways, with related hypotheses whose calls answer
on the first side: the calls answer on the second side too, and the fillings
are related, by `G` at a hole and by `S` at the answer of a call. `Q` says
which neutrals may be called. -/
theorem fill_rel {V : Type} {Q : NTree V → Prop} {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x))
    (hfun : ∀ f, Q f → ∀ g g', NeuRel G S f g g' → FunRel (SkN G S) S g g') :
    ∀ u : NTree V, AppsIn (Called Q σ φ) u →
      AppsIn (Called Q σ' φ') u ∧ SkN G S (fill σ φ u) (fill σ' φ' u) ∧
        NeuRel G S u (fill σ φ u) (fill σ' φ' u)
  | .leaf, _ => ⟨trivial, .leaf, trivial⟩
  | .stem u, hu =>
    have ih := fill_rel hφ hφ' hσ hfun u hu
    ⟨ih.1, .stem ih.2.1, trivial⟩
  | .fork u v, ⟨hu, hv⟩ =>
    have ihu := fill_rel hφ hφ' hσ hfun u hu
    have ihv := fill_rel hφ hφ' hσ hfun v hv
    ⟨⟨ihu.1, ihv.1⟩, .fork ihu.2.1 ihv.2.1, trivial⟩
  | .hole x, _ => ⟨trivial, .hyp (hσ x), hσ x⟩
  | .app f a, ⟨⟨hq, r, m, hr⟩, hf, ha⟩ => by
    obtain ⟨hf', _, nf⟩ := fill_rel hφ hφ' hσ hfun f hf
    obtain ⟨ha', ska, _⟩ := fill_rel hφ hφ' hσ hfun a ha
    obtain ⟨r', m', hr', hs⟩ := hfun f hq _ _ nf _ _ ska r m hr
    have e : fill σ φ (.app f a) = r := congrArg Prod.fst (hφ _ _ _ _ hr)
    have e' : fill σ' φ' (.app f a) = r' := congrArg Prod.fst (hφ' _ _ _ _ hr')
    rw [e, e']
    exact ⟨⟨⟨hq, r', m', hr'⟩, hf', ha'⟩, .ans hs, hs⟩

open NTree in
/-- Parametricity, for the calls allowed by `Q`: the common form of
`EvalN.free` and `EvalN.free_fo`. -/
theorem EvalN.freeQ {V : Type} {a b t : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalN a b t n cs) {Q : NTree V → Prop} (hQ : ∀ c ∈ cs, Q c.fn)
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x))
    (hfun : ∀ f, Q f → ∀ g g', NeuRel G S f g g' → FunRel (SkN G S) S g g')
    (ha : AppsIn (Called Q σ φ) a) (hb : AppsIn (Called Q σ φ) b)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  have A := h.answers_of_run hφ hr
  obtain ⟨e1, e2⟩ := (h.fill σ φ A).det hr
  have hcalls : ∀ c ∈ cs, Called Q σ φ c.fn c.arg := fun c hc => ⟨hQ c hc, _, _, A c hc⟩
  obtain ⟨ht, hcs⟩ := h.appsIn ha hb hcalls
  have A' : Answers σ' φ' cs := fun c hc => by
    obtain ⟨⟨_, _, _, e⟩, _⟩ := (fill_rel hφ hφ' hσ hfun (.app c.fn c.arg)
      ⟨hcalls c hc, (hcs c hc).1, (hcs c hc).2⟩).1
    exact hφ'.answer e
  refine ⟨e1.symm, e2.symm, h.fill σ' φ' A', ?_⟩
  rw [← e1]
  exact (fill_rel hφ hφ' hσ hfun t ht).2.1

open NTree in
/-- **Parametricity for hypotheses of function type.** Take a sealed run from
`a` and `b` to the skeleton `t` at count `n` with calls `cs`, and two fillings
`σ`, `σ'` of its holes by `G`-related trees, with calls answered truthfully.
Suppose that every pair related by `G` or by `S` is a pair of functions from
the skeleton relation `SkN G S` to `S`, and that the calls written in the
inputs (if any) are of neutrals and answer on the first side. If disp's
evaluator answers the first filling with `r` at cost `m`, then `r` is the
first filling of `t` and `m` is `n` plus what disp charges for the calls;
disp's evaluator answers the second filling with the second filling of `t`,
at `n` plus what it charges for the calls there; and the two answers are
related by `SkN G S`. -/
theorem EvalN.free {V : Type} {a b t : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalN a b t n cs) {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' ∨ S g g' → FunRel (SkN G S) S g g')
    (ha : AppsIn (Called (fun f => isNeu f = true) σ φ) a)
    (hb : AppsIn (Called (fun f => isNeu f = true) σ φ) b)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  refine h.freeQ h.calls_neu hφ hφ' hσ ?_ ha hb hr
  intro f hf g g' hn
  match f, hf, hn with
  | .hole _, _, hn => exact hfun g g' (.inl hn)
  | .app _ _, _, hn => exact hfun g g' (.inr hn)

open NTree in
/-- **Parametricity when only hypotheses are called.** If every call the
sealed run makes is a call of a hole, the answers need not be functions: it
suffices that pairs related by `G` are functions from `SkN G S` to `S`. The
conclusion is that of `EvalN.free`. -/
theorem EvalN.free_fo {V : Type} {a b t : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalN a b t n cs) (hcs : ∀ c ∈ cs, ∃ x, c.fn = .hole x)
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' → FunRel (SkN G S) S g g')
    (ha : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) a)
    (hb : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) b)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  refine h.freeQ hcs hφ hφ' hσ ?_ ha hb hr
  rintro f ⟨x, rfl⟩ g g' hn
  exact hfun g g' hn

/-- **Parametricity, for a closed function on one sealed hypothesis.** If the
sealed run of `f` finishes with skeleton `t` at count `n` making the calls
`cs`, then for hypotheses `g`, `g'` related by `G`, where pairs related by `G`
or `S` are functions from `SkN G S` to `S`: whenever disp's evaluator answers
`f g` with `r` at cost `m`, it answers `f g'` with a result related to `r` by
`SkN G S`; each answer is the skeleton `t` filled with the hypothesis and disp's
answers to the calls, at the count `n` plus what disp charges for the calls. -/
theorem sealedFn_free_theorem {f : Tree} {t : NTree Unit} {n : Nat} {cs : List (Call Unit)}
    (h : EvalN (NTree.ofTree f) (.hole ()) t n cs) {G S : Tree → Tree → Prop}
    (hfun : ∀ g g', G g g' ∨ S g g' → FunRel (SkN G S) S g g')
    {g g' : Tree} (hg : G g g') {r : Tree} {m : Nat} (hr : EvalDisp f g r m) :
    r = NTree.fill (fun _ => g) dispAns t ∧ m = n + NTree.charges (fun _ => g) dispAns cs ∧
      EvalDisp f g' (NTree.fill (fun _ => g') dispAns t)
        (n + NTree.charges (fun _ => g') dispAns cs) ∧
      SkN G S r (NTree.fill (fun _ => g') dispAns t) := by
  have hr' : EvalDisp (NTree.fill (fun _ => g) dispAns (NTree.ofTree f : NTree Unit))
      (NTree.fill (fun _ => g) dispAns (.hole ())) r m := by
    rw [NTree.fill_ofTree]; exact hr
  have := h.free dispAns_truthful dispAns_truthful (σ' := fun _ => g') (fun _ => hg) hfun
    (NTree.appsIn_ofH _ _) trivial hr'
  rwa [NTree.fill_ofTree] at this

/-- **A sealed function that applies its hypothesis is related to itself**, by
the approximation relation of relational Löb, from `G` to `SkN G S`, at every
index, whenever pairs related by `G` or `S` are related by that relation from
`SkN G S` to `S`. -/
theorem sealedFn_related {f : Tree} {t : NTree Unit} {n : Nat} {cs : List (Call Unit)}
    (h : EvalN (NTree.ofTree f) (.hole ()) t n cs) (G S : Tree → Tree → Prop)
    (hfun : ∀ g g', G g g' ∨ S g g' →
      ∀ k, ((SRel.ofRel (SkN G S)).arr (SRel.ofRel S)).R k g g') :
    ∀ k, ((SRel.ofRel G).arr (SRel.ofRel (SkN G S))).R k f f := by
  intro k j _ a a' hg r m hm _
  obtain ⟨_, _, h2, hs⟩ :=
    sealedFn_free_theorem h (fun g g' hgg => funRel_of_arr (hfun g g' hgg)) hg hm
  exact ⟨_, h2.evalD, hs⟩

/-- **The same, when the run calls only the hypothesis**: then only pairs
related by `G` need be functions, and `S` may be any relation, equality say. -/
theorem sealedFn_related_fo {f : Tree} {t : NTree Unit} {n : Nat} {cs : List (Call Unit)}
    (h : EvalN (NTree.ofTree f) (.hole ()) t n cs) (hcs : ∀ c ∈ cs, c.fn = .hole ())
    (G S : Tree → Tree → Prop)
    (hfun : ∀ g g', G g g' → ∀ k, ((SRel.ofRel (SkN G S)).arr (SRel.ofRel S)).R k g g') :
    ∀ k, ((SRel.ofRel G).arr (SRel.ofRel (SkN G S))).R k f f := by
  intro k j _ a a' hg r m hm _
  have hr' : EvalDisp (NTree.fill (fun _ => a) dispAns (NTree.ofTree f : NTree Unit))
      (NTree.fill (fun _ => a) dispAns (.hole ())) r m := by
    rw [NTree.fill_ofTree]; exact hm
  obtain ⟨_, _, h2, hs⟩ := h.free_fo (fun c hc => ⟨(), hcs c hc⟩) dispAns_truthful
    dispAns_truthful (σ' := fun _ => a') (fun _ => hg)
    (fun g g' hgg => funRel_of_arr (hfun g g' hgg)) (NTree.appsIn_ofH _ _) trivial hr'
  rw [NTree.fill_ofTree] at h2
  exact ⟨_, h2.evalD, hs⟩

/-! ## A sealed walker that may apply a hypothesis -/

/-- The walker as a function, with fuel: sealed evaluation with its count and
the calls it makes. It answers `none` where `EvalN` has no rule (a neutral
triaged, at the head of a function, or tested for being a constant function)
or the fuel runs out. -/
def runN {V : Type} : Nat → NTree V → NTree V → Option (NTree V × Nat × List (Call V))
  | 0, _, _ => none
  | _ + 1, .leaf, z => some (.stem z, 0, [])
  | _ + 1, .stem u, z => some (.fork u z, 0, [])
  | _ + 1, .hole x, z => some (.app (.hole x) z, 0, [⟨.hole x, z, false⟩])
  | _ + 1, .app f a, z => some (.app (.app f a) z, 0, [⟨.app f a, z, false⟩])
  | _ + 1, .fork .leaf y, _ => some (y, 1, [])
  | n + 1, .fork (.stem x) y, z =>
    match runN n x z with
    | none => none
    | some (xz, n1, cs1) =>
      match xz with
      | .fork .leaf w => some (w, kcN x n1 + 1, cs1)
      | xz =>
        if notKb xz then
          if isNeu y then
            match runN n xz (.app y z) with
            | none => none
            | some (r, n3, cs3) => some (r, kcN x n1 + n3 + 1, cs1 ++ ⟨y, z, true⟩ :: cs3)
          else
            match runN n y z with
            | none => none
            | some (yz, n2, cs2) =>
              match runN n xz yz with
              | none => none
              | some (r, n3, cs3) => some (r, kcN x n1 + kcN y n2 + n3 + 1, cs1 ++ cs2 ++ cs3)
        else none
  | _ + 1, .fork (.fork w _) _, .leaf => some (w, 1, [])
  | n + 1, .fork (.fork _ x) _, .stem u =>
    match runN n x u with
    | none => none
    | some (r, k, cs) => some (r, k + 1, cs)
  | n + 1, .fork (.fork _ _) y, .fork u v =>
    match runN n y u with
    | none => none
    | some (yu, n1, cs1) =>
      match runN n yu v with
      | none => none
      | some (r, n2, cs2) => some (r, n1 + n2 + 1, cs1 ++ cs2)
  | _ + 1, .fork (.fork _ _) _, .hole _ => none
  | _ + 1, .fork (.fork _ _) _, .app _ _ => none
  | _ + 1, .fork (.hole _) _, _ => none
  | _ + 1, .fork (.app _ _) _, _ => none

/-- **The walker is sound.** -/
theorem runN_sound {V : Type} : ∀ (n : Nat) (a b r : NTree V) (k : Nat) (cs : List (Call V)),
    runN n a b = some (r, k, cs) → EvalN a b r k cs := by
  intro n
  induction n with
  | zero => intro a b r k cs h; simp [runN] at h
  | succ n ih =>
    intro a b r k cs h
    match a, b with
    | .leaf, z => simp [runN] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .leaf z
    | .stem u, z => simp [runN] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .stem u z
    | .hole x, z => simp [runN] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .app rfl
    | .app f a, z => simp [runN] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .app rfl
    | .fork .leaf y, z => simp [runN] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .k y z
    | .fork (.stem x) y, z =>
      simp only [runN] at h
      rcases hx : runN n x z with _ | ⟨xz, n1, cs1⟩
      · simp [hx] at h
      · simp only [hx] at h
        match xz, h with
        | .fork .leaf w, h =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .sk (ih _ _ _ _ _ hx)
        | .fork (.hole _) _, h => simp [notKb] at h
        | .fork (.app _ _) _, h => simp [notKb] at h
        | .hole _, h => simp [notKb] at h
        | .app _ _, h => simp [notKb] at h
        | .leaf, h | .stem _, h | .fork (.stem _) _, h | .fork (.fork _ _) _, h =>
          dsimp only at h
          split at h
          case isFalse => cases h
          rename_i hnk
          split at h
          · rename_i hy
            rcases h3 : runN n _ (.app y z) with _ | ⟨r', n3, cs3⟩
            · rw [h3] at h; cases h
            · rw [h3] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .sn (ih _ _ _ _ _ hx) hnk hy (ih _ _ _ _ _ h3)
          · rename_i hy
            rcases hy' : runN n y z with _ | ⟨yz, n2, cs2⟩
            · rw [hy'] at h; cases h
            · rw [hy'] at h
              dsimp only at h
              rcases h3 : runN n _ yz with _ | ⟨r', n3, cs3⟩
              · rw [h3] at h; cases h
              · rw [h3] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact .s (ih _ _ _ _ _ hx) hnk (by simpa using hy) (ih _ _ _ _ _ hy')
                  (ih _ _ _ _ _ h3)
    | .fork (.fork w x) y, .leaf =>
      simp [runN] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .tleaf w x y
    | .fork (.fork w x) y, .stem u =>
      simp only [runN] at h
      rcases hx : runN n x u with _ | ⟨r', k', cs'⟩
      · simp [hx] at h
      · simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .tstem (ih _ _ _ _ _ hx)
    | .fork (.fork w x) y, .fork u v =>
      simp only [runN] at h
      rcases hy : runN n y u with _ | ⟨yu, n1, cs1⟩
      · simp [hy] at h
      · simp only [hy] at h
        rcases h2 : runN n yu v with _ | ⟨r', n2, cs2⟩
        · simp [h2] at h
        · simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .tfork (ih _ _ _ _ _ hy) (ih _ _ _ _ _ h2)
    | .fork (.fork _ _) _, .hole _ => simp [runN] at h
    | .fork (.fork _ _) _, .app _ _ => simp [runN] at h
    | .fork (.hole _) _, _ => simp [runN] at h
    | .fork (.app _ _) _, _ => simp [runN] at h

open Expr

/-- `callT p q` applies `p` to `q` with `p` in the second branch of an S step,
so that no K-discard tests `p`: `callT p = S (K I) p`, and `S (K I) p q = I (p q)`. -/
def callT : Tree := .stem (.stem (.fork .leaf idS))

/-- `λh. △ (h △) (h △)`, with each call made through `callT`. -/
def twiceFork : Tree :=
  lam ρ0 (.app (.app (.const .leaf) (.app (.app (.const callT) (.var none)) (.const .leaf)))
    (.app (.app (.const callT) (.var none)) (.const .leaf)))

/-- `λh. h (h △)`. -/
def nestT : Tree :=
  lam ρ0 (.app (.app (.const callT) (.var none))
    (.app (.app (.const callT) (.var none)) (.const .leaf)))

/-- `λh. h △ △`: a spine. -/
def spineT : Tree :=
  lam ρ0 (.app (.app (.const callT) (.app (.app (.const callT) (.var none)) (.const .leaf)))
    (.const .leaf))

/-- `λh. h △`, compiled plainly. -/
def plainT : Tree := lam ρ0 (.app (.var none) (.const .leaf))

/-- `λh. △ (△ △ △) △ (h △)`: triage on an answer. -/
def triageT : Tree :=
  lam ρ0 (.app (.const (.fork (.fork .leaf .leaf) .leaf))
    (.app (.app (.const callT) (.var none)) (.const .leaf)))


/-- `λh. (△ (h △) △) △`: applies a value with an answer at its head, which
the K-discard would test. -/
def ktestT : Tree :=
  lam ρ0 (.app (.app (.app (.const .leaf) (.app (.app (.const callT) (.var none)) (.const .leaf)))
    (.const .leaf)) (.const .leaf))

/-- The answer `h △`, as a skeleton. -/
def hLeaf : NTree Unit := .app (.hole ()) .leaf

/-- **A function that applies its hypothesis twice**, found by the walker:
`λh. △ (h △) (h △)` answers `△ (h △) (h △)` at sealed count 12, with two calls
of `h` on `△`, each made as the second branch of an S step. -/
theorem twiceFork_sealed :
    runN 300 (ofTree twiceFork : NTree Unit) (.hole ()) =
      some (.fork hLeaf hLeaf, 12, [⟨.hole (), .leaf, true⟩, ⟨.hole (), .leaf, true⟩]) := by
  decide

/-- So, for every hypothesis `g` that answers `△` with `r` at cost `m`, disp's
evaluator answers `twiceFork g` with `△ r r` at cost `12 + 2 · kc g m`: each
call costs `m`, or nothing when `g` is written as a constant function. -/
theorem twiceFork_cost {g r : Tree} {m : Nat} (hg : EvalDisp g .leaf r m) :
    EvalDisp twiceFork g (.fork r r) (12 + (kc g m + kc g m)) := by
  have h := runN_sound _ _ _ _ _ _ twiceFork_sealed
  have hA : Answers (fun _ => g) dispAns
      [(⟨.hole (), .leaf, true⟩ : Call Unit), ⟨.hole (), .leaf, true⟩] := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc
    subst hc
    exact dispAns_truthful.answer hg
  have := h.fill (fun _ => g) dispAns hA
  simp only [NTree.fill_ofTree, NTree.fill, hLeaf, charges, charge, List.map, List.sum_cons,
    List.sum_nil, ite_true, dispAns_truthful _ _ _ _ hg] at this
  simpa using this

/-- An argument built from an answer: `λh. h (h △)`. -/
theorem nestT_sealed :
    runN 300 (ofTree nestT : NTree Unit) (.hole ()) =
      some (.app (.hole ()) hLeaf, 10, [⟨.hole (), .leaf, true⟩, ⟨.hole (), hLeaf, true⟩]) := by
  decide

/-- A spine: `λh. h △ △` calls the answer of `h △`. -/
theorem spineT_sealed :
    runN 300 (ofTree spineT : NTree Unit) (.hole ()) =
      some (.app hLeaf .leaf, 9, [⟨.hole (), .leaf, true⟩, ⟨hLeaf, .leaf, true⟩]) := by
  decide

/-- Two hypotheses: `callT h` applied to `k △`, built from another hole. -/
theorem twoHoles_sealed :
    runN 20 (.fork (.stem (ofTree (.fork .leaf idS))) (.hole true) : NTree Bool)
        (.fork (.hole false) .leaf) =
      some (.app (.hole true) (.fork (.hole false) .leaf), 2,
        [⟨.hole true, .fork (.hole false) .leaf, true⟩]) := by
  decide

/-- **The walker still refuses to inspect.** It refuses `λh. h △` compiled
plainly, whose S step tests whether `h` is a constant function; triage on the
answer `h △`; and applying `△ (h △) △`, whose S step tests whether a value with
an answer at its head is a constant function. -/
theorem walker_refuses :
    runN 300 (ofTree plainT : NTree Unit) (.hole ()) = none ∧
    runN 300 (ofTree triageT : NTree Unit) (.hole ()) = none ∧
    runN 300 (ofTree ktestT : NTree Unit) (.hole ()) = none ∧
    ¬ NotK (.fork hLeaf .leaf : NTree Unit) ∧ ¬ NotK hLeaf := by
  decide

/-- **The K-discard on a hypothesis cannot be charged as a call.** `△ △ △` and
`△ (△ △ △) △` both answer `△` on `△` at cost 1, but disp's evaluator runs the
plainly compiled `λh. h △` on them at costs 2 and 3: on the first the K-discard
reads the answer off without making the call. -/
theorem plain_kdiscard_inspects :
    runDisp 10 (fork leaf leaf) leaf = some (leaf, 1) ∧
    runDisp 10 (fork (fork leaf leaf) leaf) leaf = some (leaf, 1) ∧
    runDisp 50 plainT (fork leaf leaf) = some (leaf, 2) ∧
    runDisp 50 plainT (fork (fork leaf leaf) leaf) = some (leaf, 3) := by
  decide

/-- **The C fast-path makes the charge of a call depend on the hypothesis.**
On the same two hypotheses, `S △ h` applied to `△` costs 1 and 2: the call
`h △` is the second branch of an S step, and disp charges nothing for it when
`h` is written as a constant function. This is what `Call.sb` records. A call
made by triage, in `△ (△ △ h) △` applied to `△ △`, is charged in full: on
`h = △ △ △` it costs 2. -/
theorem cfast_charges :
    runN 10 (.fork (.stem .leaf) (.hole ()) : NTree Unit) .leaf =
      some (.fork .leaf hLeaf, 1, [⟨.hole (), .leaf, true⟩]) ∧
    runDisp 10 (fork (stem leaf) (fork leaf leaf)) leaf = some (fork leaf leaf, 1) ∧
    runDisp 10 (fork (stem leaf) (fork (fork leaf leaf) leaf)) leaf = some (fork leaf leaf, 2) ∧
    runN 10 (.fork (.fork .leaf (.hole ())) .leaf : NTree Unit) (.stem .leaf) =
      some (hLeaf, 1, [⟨.hole (), .leaf, false⟩]) ∧
    runDisp 10 (fork (fork leaf (fork leaf leaf)) leaf) (stem leaf) = some (leaf, 2) := by
  decide

end Tree
end TreeCalculus

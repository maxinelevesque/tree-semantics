/-
# A model of disp's walker with stand-ins, and its soundness

disp checks a function by running its walker, `walk_with` in
`lib/kernel/kernel.disp`, on a hypothesis. On the way the walker meets other
symbolic values: the answers of calls of a hypothesis, a pending `tree_eq x`, a
stuck eliminator. Each is a stand-in, a fork that disp recognises by its
signature, and the stand-in is not the value it stands for. In its fork case
the walker triages on the head of the function, and, when the head is a fork,
on the argument, without asking whether either is a stand-in; it refuses only
a neutral as the argument. So it reads the encoding of a hypothesis at the
head, and of a pending operation as an argument, and checks a branch the value
may not take. The patch checks both places for every kind of stand-in.

Here trees carry three kinds of stand-in (`STree`): a hypothesis, the answer of
a call, and a pending operation `op o a`, whose real value is a fixed function
of its filled argument. Each has an encoding, always a fork (`Enc`). One
relation, `Walk`, models the tree-calculus core of `walk_with`, given which
stand-ins it reads by their encoding (`Reader`): it records the calls of stand-ins,
takes S steps strictly (both branches, no K-discard), and runs inputs with no
stand-ins on disp's evaluator.

* `STree`, `Enc`, `encT`, `fill`, `Answers`   trees with stand-ins; their encodings, forks;
                                    filling hypotheses, call answers and pending operations;
                                    call answers that are disp's
* `Reader.leaky`, `Reader.guarded`, `Reader.faithful`   what disp's walker as it is, the
                                    patched walker and the redesign read by the encoding
* `Walk`, `walk`, `walk_sound`      the walker as a relation, and with fuel, sound
* `Walk.sound`                      **a walker is sound when every stand-in it may read fills
                                    to the same tree through its encoding**: the filled run is
                                    a run of disp's evaluator
* `Walk.guarded_sound`, `guarded_fill`   **the patched walker is sound**, for every filling of
                                    the hypotheses, every meaning of the pending operations, and
                                    call answers that are disp's
* `Walk.mono`, `Walk.guarded_leaky`   the patch only removes runs
* `guarded_examples`                the patched walker accepts `λh. △ (h △) (h △)`, and
                                    `λh. h △` compiled plainly, which `EvalN` refuses
* `leaky_head_unsound`              **reading a hypothesis at the head is unsound for every
                                    encoding**: `zero` or `succ zero` disagrees with whatever
                                    the walker as it is answers
* `twoT_walk`, `leaky_twoT_unsound`   disp's `f`: the walker as it is answers `zero` on a
                                    hypothesis, the patched walker refuses, and `f zero = 2`
* `kPending_walk`, `leaky_op_unsound`   **guarding neutrals is not enough**, in the model: a
                                    pending operation read as a triage argument, under the
                                    schematic encoding `dispEnc`, gives an answer that stands
                                    for no filling (disp's own instances are observed, not
                                    proved: docs/out/for-disp/walker-head-gap.md)
* `Faithful`, `hole_not_faithful`, `app_not_faithful`, `neu_not_faithful`,
  `kPending_not_faithful`           a faithful stand-in's encoding fills to its real value;
                                    hypotheses never are, call answers are not for every way
                                    of answering calls, chains of calls rooted at a hypothesis
                                    are not even with disp's own answers, and a tagged pending
                                    operation is not
* `Walk.faithful_sound`             **reading faithful pending operations is sound**, at the
                                    head and as a triage argument
* `template`, `tmplEnc`, `tmpl_faithful`, `redesign_sound`   **a pending operation represented
                                    by its real closure is faithful**: the sealed run of the
                                    operation on a hole builds the closure around the hole, and
                                    a walker that reads such stand-ins and refuses only
                                    hypotheses, call answers and operations without a
                                    template is sound
* `kPending_redesign`               the pending `K h` so represented: read, and answered as disp
                                    answers every filling

Not proved here. Counts are not tracked: the strict S step evaluates the second
branch where disp's K-discard skips it, and no one count serves every filling
(`plain_kdiscard_inspects`). The stand-ins are a constructor of their own; in
disp a stand-in is its encoding, recognised by its signature, so a run that
takes a stand-in apart and builds the same fork again means its encoding here
and the stand-in in disp. The soundness theorems do not depend on this (the
patched walker never takes a stand-in apart, the redesigned one only those
whose encoding is their value), and the counterexamples answer trees with no
stand-ins. Only the tree-calculus core of `walk_with` is modelled: no `tree_eq`
decision, no eliminators, `Acc` or `is_neutral` callback, no typing of results,
no refusal of forged neutrals. A call of a pending operation is recorded as a
call, whose answer the model treats as a neutral, where disp extends the chain
with another pending value (`wait elim_stuck …`); so the model's walker as it
is refuses some triage arguments that disp's reads, and models disp's
leakiness from below. This does not touch the patched walker, which refuses
every stand-in, nor the redesign, which reads only templated operations. The
walker as it is refuses call answers as triage arguments, since disp's answers
of calls of a hypothesis are neutrals. The encoding `dispEnc` of the examples
is schematic: signature-tagged forks in the manner of disp's `wait` trees, not
disp's actual trees (in disp a hypothesis and the answers of its calls share
`hyp_sig`, and `wait g a x` answers `g a x`), so `leaky_op_unsound` is a
counterexample in the model; `leaky_head_unsound` holds for every encoding. A pending
operation has one argument. The redesign is proved for operations whose sealed
run on a hole answers a fork (`templated`); whether disp's `tree_eq` and
eliminators have such runs, and whether disp can represent them so, is not
checked. Nothing says the patched walker accepts every function that does not
inspect its hypothesis.
-/
import TreeCalculus.SealingFn
import TreeCalculus.SealingSplit

namespace TreeCalculus
namespace Tree

/-! ## Trees with stand-ins -/

/-- Trees with stand-ins for symbolic values: a hypothesis (`hole`), the
answer of a call of a symbolic value on an argument (`app`), and a pending
operation `op o a`, whose real value is computed from the filled argument by a
fixed function (disp's pending `tree_eq x`, or a stuck eliminator). -/
inductive STree (V O : Type) where
  | leaf : STree V O
  | stem : STree V O → STree V O
  | fork : STree V O → STree V O → STree V O
  | hole : V → STree V O
  | app : STree V O → STree V O → STree V O
  | op : O → STree V O → STree V O
  deriving DecidableEq, Repr

/-- A call of a symbolic value made by a walker run: the function and its argument. -/
structure SCall (V O : Type) where
  fn : STree V O
  arg : STree V O
  deriving DecidableEq, Repr

namespace STree
variable {V O : Type}

/-- A stand-in: a hypothesis, a call answer, or a pending operation. -/
def isSym : STree V O → Bool
  | hole _ => true
  | app _ _ => true
  | op _ _ => true
  | _ => false

/-- A neutral, in disp's sense: a hypothesis or the answer of a call. -/
def isNeu : STree V O → Bool
  | hole _ => true
  | app _ _ => true
  | _ => false

/-- No stand-in anywhere. -/
def isFree : STree V O → Bool
  | leaf => true
  | stem u => isFree u
  | fork u v => isFree u && isFree v
  | _ => false

/-- A tree as a tree with no stand-ins. -/
def ofTree : Tree → STree V O
  | .leaf => leaf
  | .stem u => stem (ofTree u)
  | .fork u v => fork (ofTree u) (ofTree v)

/-- The tree, if there are no stand-ins. -/
def closed? : STree V O → Option Tree
  | leaf => some .leaf
  | stem u =>
    match closed? u with
    | some a => some (.stem a)
    | none => none
  | fork u v =>
    match closed? u, closed? v with
    | some a, some b => some (.fork a b)
    | _, _ => none
  | _ => none

theorem closed?_some : ∀ {s : STree V O} {t : Tree}, closed? s = some t → s = ofTree t
  | leaf, t, h => by simp [closed?] at h; subst h; rfl
  | stem u, t, h => by
    simp only [closed?] at h
    split at h
    · rename_i a ha
      cases h
      rw [closed?_some ha]; rfl
    · cases h
  | fork u v, t, h => by
    simp only [closed?] at h
    split at h
    · rename_i a b ha hb
      cases h
      rw [closed?_some ha, closed?_some hb]; rfl
    · cases h
  | hole _, _, h => by simp [closed?] at h
  | app _ _, _, h => by simp [closed?] at h
  | op _ _, _, h => by simp [closed?] at h

theorem isFree_ofTree : ∀ t : Tree, isFree (ofTree t : STree V O) = true
  | .leaf => rfl
  | .stem u => by simp [ofTree, isFree, isFree_ofTree u]
  | .fork u v => by simp [ofTree, isFree, isFree_ofTree u, isFree_ofTree v]

theorem isSym_of_isFree {s : STree V O} (h : isFree s = true) : isSym s = false := by
  cases s <;> simp_all [isFree, isSym]

/-! ### Encodings -/

/-- How the walker sees a stand-in if it reads it: a fork, given by its two
children. A hypothesis is a closed record; a call answer and a pending
operation may carry their parts. -/
structure Enc (V O : Type) where
  hole : V → Tree × Tree
  app : STree V O → STree V O → STree V O × STree V O
  op : O → STree V O → STree V O × STree V O

/-- The two children of a stand-in's encoding (`(△, △)` off stand-ins, unused). -/
def Enc.pair (E : Enc V O) : STree V O → STree V O × STree V O
  | .hole x => (ofTree (E.hole x).1, ofTree (E.hole x).2)
  | .app f a => E.app f a
  | .op o a => E.op o a
  | _ => (.leaf, .leaf)

/-- A stand-in's encoding, always a fork. -/
def encT (E : Enc V O) (s : STree V O) : STree V O := fork (E.pair s).1 (E.pair s).2

/-! ### Filling -/

/-- Fill the stand-ins: a hole by `σ`, a call answer by `φ` on the filled
function and argument, and a pending operation `op o a` by its real value
`R o` on the filled argument. -/
def fill (R : O → Tree → Tree) (σ : V → Tree) (φ : Tree → Tree → Tree) : STree V O → Tree
  | leaf => .leaf
  | stem u => .stem (fill R σ φ u)
  | fork u v => .fork (fill R σ φ u) (fill R σ φ v)
  | hole x => σ x
  | app f a => φ (fill R σ φ f) (fill R σ φ a)
  | op o a => R o (fill R σ φ a)

theorem fill_ofTree (R : O → Tree → Tree) (σ : V → Tree) (φ : Tree → Tree → Tree) :
    ∀ t : Tree, fill R σ φ (ofTree t) = t
  | .leaf => rfl
  | .stem u => by simp [fill, ofTree, fill_ofTree R σ φ u]
  | .fork u v => by simp [fill, ofTree, fill_ofTree R σ φ u, fill_ofTree R σ φ v]

/-- `φ` answers every call in `cs` as disp's evaluator does, once filled. -/
def Answers (R : O → Tree → Tree) (σ : V → Tree) (φ : Tree → Tree → Tree)
    (cs : List (SCall V O)) : Prop :=
  ∀ c ∈ cs, EvalD (fill R σ φ c.fn) (fill R σ φ c.arg) (φ (fill R σ φ c.fn) (fill R σ φ c.arg))

/-- A stand-in is **faithful** when filling its encoding gives its real value,
for every filling. -/
def Faithful (E : Enc V O) (R : O → Tree → Tree) (s : STree V O) : Prop :=
  ∀ σ φ, fill R σ φ (encT E s) = fill R σ φ s

/-- An operation is faithful when all its stand-ins are. -/
def FaithfulOp (E : Enc V O) (R : O → Tree → Tree) (o : O) : Prop :=
  ∀ a, Faithful E R (op o a)

end STree

open STree

/-! ## The walker -/

/-- Which stand-ins a walker reads by their encoding: at the head of an applied
fork (`head`), and as the argument of a triage (`arg`). -/
structure Reader (V O : Type) where
  head : STree V O → Bool
  arg : STree V O → Bool

namespace Reader
variable {V O : Type}

/-- disp's walker as it is: it reads every stand-in at the head, and refuses
only neutrals (hypotheses and call answers) as the argument of a triage. -/
def leaky : Reader V O := ⟨isSym, fun s => isSym s && !isNeu s⟩

/-- The patched walker: it reads nothing. -/
def guarded : Reader V O := ⟨fun _ => false, fun _ => false⟩

/-- Pending operations marked by `faith`. -/
def opIn (faith : O → Bool) : STree V O → Bool
  | .op o _ => faith o
  | _ => false

/-- A walker that reads the pending operations marked by `faith`, at both
places, and refuses hypotheses and call answers. -/
def faithful (faith : O → Bool) : Reader V O := ⟨opIn faith, opIn faith⟩

end Reader

/-- The tree-calculus core of disp's walker `walk_with`, with the stand-ins it
reads given by `P` and their encodings by `E`: `Walk E P f x r cs` says that
the walker, run on `f` applied to `x`, answers `r`, making the calls `cs`.
On inputs with no stand-ins it uses disp's evaluator (`native`); a stand-in
applied is called (`call`); otherwise it goes by the shape of `f`, with a
strict S step (`s`: both branches, no K-discard). A stand-in at the head of an
applied fork, or as the argument of a triage, is read by its encoding when `P`
says so (`head`, `arg`), and otherwise the walker has no rule: it refuses. -/
inductive Walk {V O : Type} (E : Enc V O) (P : Reader V O) :
    STree V O → STree V O → STree V O → List (SCall V O) → Prop where
  | native {f x r : Tree} : EvalD f x r → Walk E P (ofTree f) (ofTree x) (ofTree r) []
  | leaf (z) : Walk E P .leaf z (.stem z) []
  | stem (u z) : Walk E P (.stem u) z (.fork u z) []
  | k (y z) : Walk E P (.fork .leaf y) z y []
  | s {c b x cx bx r cs1 cs2 cs3} : Walk E P c x cx cs1 → Walk E P b x bx cs2 →
      Walk E P cx bx r cs3 → Walk E P (.fork (.stem c) b) x r (cs1 ++ cs2 ++ cs3)
  | tleaf (tc td b) : Walk E P (.fork (.fork tc td) b) .leaf tc []
  | tstem {tc td b u r cs} : Walk E P td u r cs → Walk E P (.fork (.fork tc td) b) (.stem u) r cs
  | tfork {tc td b l r bl res cs1 cs2} : Walk E P b l bl cs1 → Walk E P bl r res cs2 →
      Walk E P (.fork (.fork tc td) b) (.fork l r) res (cs1 ++ cs2)
  | call {f x} : isSym f = true → Walk E P f x (.app f x) [⟨f, x⟩]
  | head {s b x r cs} : isSym s = true → P.head s = true →
      Walk E P (.fork (encT E s) b) x r cs →
      Walk E P (.fork s b) x r cs
  | arg {tc td b s r cs} : isSym s = true → P.arg s = true →
      Walk E P (.fork (.fork tc td) b) (encT E s) r cs →
      Walk E P (.fork (.fork tc td) b) s r cs

/-! ## Soundness -/

/-- disp's S step with both branches evaluated: when the first branch answers
a constant function `△ △ w`, applying it to the second branch's answer gives
`w`, which is what disp's K-discard answers without evaluating that branch. -/
theorem evalD_s_strict {c b x cx bx r : Tree} (h1 : EvalD c x cx) (h2 : EvalD b x bx)
    (h3 : EvalD cx bx r) : EvalD (.fork (.stem c) b) x r := by
  by_cases hk : ∃ w, cx = .fork .leaf w
  · obtain ⟨w, rfl⟩ := hk
    cases h3
    exact .sk h1
  · exact .s h1 (fun w e => hk ⟨w, e⟩) h2 h3

namespace Walk
variable {V O : Type} {E : Enc V O} {P : Reader V O}

theorem answers_append {R : O → Tree → Tree} {σ : V → Tree} {φ : Tree → Tree → Tree}
    {cs ds : List (SCall V O)} (h : Answers R σ φ (cs ++ ds)) :
    Answers R σ φ cs ∧ Answers R σ φ ds :=
  ⟨fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩

/-- **A walker that reads only faithful stand-ins is sound.** If the walker
runs `f` on `x` to `r`, making the calls `cs`, then for every filling whose
call answers are disp's on those calls, and under which every stand-in the
walker may read is filled the same through its encoding, disp's evaluator runs
the filled `f` on the filled `x` to the filled `r`. -/
theorem sound {f x r : STree V O} {cs : List (SCall V O)} (h : Walk E P f x r cs)
    (R : O → Tree → Tree) (σ : V → Tree) (φ : Tree → Tree → Tree)
    (hread : ∀ s, P.head s = true ∨ P.arg s = true → fill R σ φ (encT E s) = fill R σ φ s)
    (hφ : Answers R σ φ cs) : EvalD (fill R σ φ f) (fill R σ φ x) (fill R σ φ r) := by
  induction h with
  | native h => rw [fill_ofTree, fill_ofTree, fill_ofTree]; exact h
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | s _ _ _ ih1 ih2 ih3 =>
    obtain ⟨h12, h3⟩ := answers_append hφ
    obtain ⟨h1, h2⟩ := answers_append h12
    exact evalD_s_strict (ih1 h1) (ih2 h2) (ih3 h3)
  | tleaf tc td b => exact .tleaf _ _ _
  | tstem _ ih => exact .tstem (ih hφ)
  | tfork _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := answers_append hφ
    exact .tfork (ih1 h1) (ih2 h2)
  | call _ => exact hφ _ (List.mem_singleton_self _)
  | @head s b x r cs _ hp _ ih =>
    have := ih hφ
    simp only [fill] at this ⊢
    rwa [← hread s (.inl hp)]
  | @arg tc td b s r cs _ hp _ ih =>
    have := ih hφ
    rwa [hread s (.inr hp)] at this

/-- **The patched walker is sound**, for every filling of the hypotheses, every
meaning of the pending operations, and every answer of the calls that is
disp's. -/
theorem guarded_sound {f x r : STree V O} {cs : List (SCall V O)}
    (h : Walk E Reader.guarded f x r cs) (R : O → Tree → Tree) (σ : V → Tree)
    (φ : Tree → Tree → Tree) (hφ : Answers R σ φ cs) :
    ∃ n, EvalDisp (fill R σ φ f) (fill R σ φ x) (fill R σ φ r) n :=
  (h.sound R σ φ (fun _ hs => by simp [Reader.guarded] at hs) hφ).disp

/-- **Reading faithful pending operations is sound**: the walker that reads the
operations marked by `faith`, all faithful, and refuses hypotheses and call
answers. -/
theorem faithful_sound {faith : O → Bool} {R : O → Tree → Tree}
    (hfaith : ∀ o, faith o = true → FaithfulOp E R o) {f x r : STree V O}
    {cs : List (SCall V O)} (h : Walk E (Reader.faithful faith) f x r cs) (σ : V → Tree)
    (φ : Tree → Tree → Tree) (hφ : Answers R σ φ cs) :
    ∃ n, EvalDisp (fill R σ φ f) (fill R σ φ x) (fill R σ φ r) n := by
  refine (h.sound R σ φ (fun s hs => ?_) hφ).disp
  have hs' : Reader.opIn faith s = true := by
    rcases hs with hs | hs <;> exact hs
  match s, hs' with
  | .op o a, hs' => exact hfaith o hs' a σ φ

/-- A run on inputs with no stand-ins has a result with none, makes no calls,
and is a run of disp's evaluator. -/
theorem free {f x r : STree V O} {cs : List (SCall V O)} (h : Walk E P f x r cs)
    (hf : isFree f = true) (hx : isFree x = true) :
    isFree r = true ∧ cs = [] ∧
      ∀ (R : O → Tree → Tree) σ φ, EvalD (fill R σ φ f) (fill R σ φ x) (fill R σ φ r) := by
  induction h with
  | native h =>
    refine ⟨isFree_ofTree _, rfl, fun R σ φ => ?_⟩
    rw [fill_ofTree, fill_ofTree, fill_ofTree]; exact h
  | leaf z => exact ⟨by simpa [isFree] using hx, rfl, fun _ _ _ => .leaf _⟩
  | stem u z => exact ⟨by simp [isFree] at hf ⊢; exact ⟨hf, hx⟩, rfl, fun _ _ _ => .stem _ _⟩
  | k y z => exact ⟨by simp [isFree] at hf; exact hf, rfl, fun _ _ _ => .k _ _⟩
  | s _ _ _ ih1 ih2 ih3 =>
    simp only [isFree, Bool.and_eq_true] at hf
    obtain ⟨r1, e1, h1⟩ := ih1 hf.1 hx
    obtain ⟨r2, e2, h2⟩ := ih2 hf.2 hx
    obtain ⟨r3, e3, h3⟩ := ih3 r1 r2
    subst e1 e2 e3
    exact ⟨r3, rfl, fun R σ φ => evalD_s_strict (h1 R σ φ) (h2 R σ φ) (h3 R σ φ)⟩
  | tleaf tc td b =>
    simp only [isFree, Bool.and_eq_true] at hf
    exact ⟨hf.1.1, rfl, fun _ _ _ => .tleaf _ _ _⟩
  | tstem _ ih =>
    simp only [isFree, Bool.and_eq_true] at hf hx
    obtain ⟨r1, e1, h1⟩ := ih hf.1.2 hx
    exact ⟨r1, e1, fun R σ φ => .tstem (h1 R σ φ)⟩
  | tfork _ _ ih1 ih2 =>
    simp only [isFree, Bool.and_eq_true] at hf hx
    obtain ⟨r1, e1, h1⟩ := ih1 hf.2 hx.1
    obtain ⟨r2, e2, h2⟩ := ih2 r1 hx.2
    subst e1 e2
    exact ⟨r2, rfl, fun R σ φ => .tfork (h1 R σ φ) (h2 R σ φ)⟩
  | call hs => rw [isSym_of_isFree hf] at hs; cases hs
  | head hs _ _ _ =>
    simp only [isFree, Bool.and_eq_true] at hf
    rw [isSym_of_isFree hf.1] at hs; cases hs
  | arg hs _ _ _ => rw [isSym_of_isFree hx] at hs; cases hs

end Walk

namespace Walk
variable {V O : Type} {E : Enc V O}

/-- A walker that reads less has fewer runs: every run of `P` is a run of any
`Q` that reads at least what `P` reads. In particular every run of the patched
walker is a run of the walker as it is. -/
theorem mono {P Q : Reader V O} (hh : ∀ s, P.head s = true → Q.head s = true)
    (ha : ∀ s, P.arg s = true → Q.arg s = true) {f x r : STree V O} {cs : List (SCall V O)}
    (h : Walk E P f x r cs) : Walk E Q f x r cs := by
  induction h with
  | native h => exact .native h
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf tc td b => exact .tleaf tc td b
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2
  | call hs => exact .call hs
  | head hs hp _ ih => exact .head hs (hh _ hp) ih
  | arg hs hp _ ih => exact .arg hs (ha _ hp) ih

theorem guarded_leaky {f x r : STree V O} {cs : List (SCall V O)}
    (h : Walk E Reader.guarded f x r cs) : Walk E Reader.leaky f x r cs :=
  h.mono (fun _ hs => by simp [Reader.guarded] at hs) (fun _ hs => by simp [Reader.guarded] at hs)

end Walk

/-! ## The walker as a function -/

/-- The walker with fuel. On inputs with no stand-ins it runs disp's evaluator
with the same fuel; it answers `none` where `Walk` has no rule or the fuel runs out. -/
def walk {V O : Type} (E : Enc V O) (P : Reader V O) :
    Nat → STree V O → STree V O → Option (STree V O × List (SCall V O))
  | 0, _, _ => none
  | n + 1, f, x =>
    if f.isSym then some (.app f x, [⟨f, x⟩]) else
    match f.closed?, x.closed? with
    | some f', some x' =>
      match runDisp (n + 1) f' x' with
      | some (r, _) => some (ofTree r, [])
      | none => none
    | _, _ =>
      match f, x with
      | .leaf, x => some (.stem x, [])
      | .stem u, x => some (.fork u x, [])
      | .fork .leaf y, _ => some (y, [])
      | .fork (.stem c) b, x =>
        match walk E P n c x with
        | none => none
        | some (cx, cs1) =>
          match walk E P n b x with
          | none => none
          | some (bx, cs2) =>
            match walk E P n cx bx with
            | none => none
            | some (r, cs3) => some (r, cs1 ++ cs2 ++ cs3)
      | .fork (.fork tc _) _, .leaf => some (tc, [])
      | .fork (.fork _ td) _, .stem u => walk E P n td u
      | .fork (.fork _ _) b, .fork l r =>
        match walk E P n b l with
        | none => none
        | some (bl, cs1) =>
          match walk E P n bl r with
          | none => none
          | some (res, cs2) => some (res, cs1 ++ cs2)
      | .fork (.fork tc td) b, s =>
        if s.isSym && P.arg s then walk E P n (.fork (.fork tc td) b) (encT E s) else none
      | .fork s b, x =>
        if s.isSym && P.head s then walk E P n (.fork (encT E s) b) x else none
      | _, _ => none

/-- **The walker as a function is sound**: what it answers is a run of `Walk`. -/
theorem walk_sound {V O : Type} (E : Enc V O) (P : Reader V O) :
    ∀ (n : Nat) (f x r : STree V O) (cs : List (SCall V O)),
      walk E P n f x = some (r, cs) → Walk E P f x r cs := by
  intro n
  induction n with
  | zero => intro f x r cs h; simp [walk] at h
  | succ n ih =>
    intro f x r cs h
    simp only [walk] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .call hs
    · split at h
      · rename_i f' x' hf hx
        split at h
        · rename_i r' k hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [closed?_some hf, closed?_some hx]
          exact .native (runDisp_sound _ _ _ _ _ hr).evalD
        · cases h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .leaf _
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .stem _ _
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .k _ _
        · split at h
          · cases h
          · rename_i cx cs1 h1
            split at h
            · cases h
            · rename_i bx cs2 h2
              split at h
              · cases h
              · rename_i r3 cs3 h3
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact .s (ih _ _ _ _ h1) (ih _ _ _ _ h2) (ih _ _ _ _ h3)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .tleaf _ _ _
        · exact .tstem (ih _ _ _ _ h)
        · split at h
          · cases h
          · rename_i bl cs1 h1
            split at h
            · cases h
            · rename_i res cs2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .tfork (ih _ _ _ _ h1) (ih _ _ _ _ h2)
        · split at h
          · rename_i hs
            simp only [Bool.and_eq_true] at hs
            exact .arg hs.1 hs.2 (ih _ _ _ _ h)
          · cases h
        · split at h
          · rename_i hs
            simp only [Bool.and_eq_true] at hs
            exact .head hs.1 hs.2 (ih _ _ _ _ h)
          · cases h
        · cases h

/-! ## disp's answers, and a model of disp's encodings -/

/-- disp's answer on a call, chosen classically (`△` where disp has none). -/
noncomputable def dispRes (f a : Tree) : Tree := (dispAns f a).1

theorem dispRes_eq {f a r : Tree} (h : EvalD f a r) : dispRes f a = r := by
  obtain ⟨n, hn⟩ := h.disp
  simp [dispRes, dispAns_truthful f a r n hn]

/-- disp's answers answer every call that ends. -/
theorem answers_dispRes {V O : Type} {R : O → Tree → Tree} {σ : V → Tree}
    {cs : List (SCall V O)}
    (h : ∀ c ∈ cs, ∃ r, EvalD (fill R σ dispRes c.fn) (fill R σ dispRes c.arg) r) :
    Answers R σ dispRes cs := by
  intro c hc
  obtain ⟨r, hr⟩ := h c hc
  rw [dispRes_eq hr]; exact hr

/-- **The patched walker against disp's own answers**: filling the hypotheses
by any `σ` and answering calls as disp does, if every call the run makes
ends, disp's evaluator runs the filled inputs to the filled result. -/
theorem guarded_fill {V O : Type} {E : Enc V O} {f x r : STree V O} {cs : List (SCall V O)}
    (h : Walk E Reader.guarded f x r cs) (R : O → Tree → Tree) (σ : V → Tree)
    (hc : ∀ c ∈ cs, ∃ r, EvalD (fill R σ dispRes c.fn) (fill R σ dispRes c.arg) r) :
    ∃ n, EvalDisp (fill R σ dispRes f) (fill R σ dispRes x) (fill R σ dispRes r) n :=
  Walk.guarded_sound h R σ dispRes (answers_dispRes hc)

/-- A number in unary stems. -/
def natTree : Nat → Tree
  | 0 => .leaf
  | n + 1 => .stem (natTree n)

/-- Schematic signature-tagged encodings, in the manner of disp's stand-ins
recognised by `has_sig`, but not disp's actual trees: hypothesis `n` is the record `△ (△ △) n`; the answer of `f` on `a`
is `△ (△ (△ △)) (△ f a)`; the pending operation `g` on `a` is
`△ (△ g) (△ △ a)`, the deferred application `g` tagged by `g`. Operations are
named by their trees, and `dispRes g` is the real value of `g a`. -/
def dispEnc : Enc Nat Tree where
  hole n := (.stem .leaf, natTree n)
  app f a := (ofTree (.stem (.stem .leaf)), .fork f a)
  op g a := (ofTree (.stem g), .fork .leaf a)

/-- **What the patched walker accepts.** `λh. △ (h △) (h △)` makes two calls;
`λh. h △` compiled plainly makes one, through a strict S step whose first
branch answers `h` itself. `EvalN` refuses the second, at the K-discard; the
strict step needs no test, and its result stands for every filling, but its
count does not (`plain_kdiscard_inspects`). -/
theorem guarded_examples :
    walk dispEnc Reader.guarded 30 (ofTree twiceFork) (.hole 0) =
      some (.fork (.app (.hole 0) .leaf) (.app (.hole 0) .leaf),
        [⟨.hole 0, .leaf⟩, ⟨.hole 0, .leaf⟩]) ∧
    walk dispEnc Reader.guarded 30 (ofTree plainT) (.hole 0) =
      some (.app (.hole 0) .leaf, [⟨.hole 0, .leaf⟩]) ∧
    runN 300 (NTree.ofTree plainT : NTree Unit) (.hole ()) = none :=
  ⟨by decide, by decide, walker_refuses.1⟩

/-! ## The walker as it is reads a hypothesis at the head -/

/-- **Reading a hypothesis at the head is unsound, whatever its encoding.** For
every encoding of hypotheses and every hypothesis `v`, there are `y`, `z` and a
natural `n`, `zero` or `succ zero`, such that disp's evaluator answers
`△ n y z`, while every answer of the walker as it is on `△ v y` applied to `z`,
filled with `n`, differs from disp's: the walker ran the encoding instead. -/
theorem leaky_head_unsound {V O : Type} (E : Enc V O) (R : O → Tree → Tree) (v : V) :
    ∃ y z n, (n = .leaf ∨ n = oneD) ∧ (∃ r k, EvalDisp (.fork n y) z r k) ∧
      ∀ r cs, Walk E Reader.leaky (.fork (.hole v) (ofTree y)) (ofTree z) r cs →
        ∀ φ, ¬ ∃ k, EvalDisp (.fork n y) z (fill R (fun _ => n) φ r) k := by
  obtain ⟨y, z, n, hn, hrun, hne⟩ := head_reads_encoding (.fork (E.hole v).1 (E.hole v).2)
  refine ⟨y, z, n, hn, hrun, ?_⟩
  intro r cs hw φ ⟨k, hk⟩
  have key : ∀ F X, Walk E Reader.leaky F X r cs → F = .fork (.hole v) (ofTree y) →
      X = ofTree z → EvalD (.fork (.fork (E.hole v).1 (E.hole v).2) y) z
        (fill R (fun _ => n) φ r) := by
    intro F X hw hF hX
    cases hw with
    | @native f' _ _ _ =>
      have := isFree_ofTree (V := V) (O := O) f'
      rw [hF] at this; simp [isFree] at this
    | head _ _ hw' =>
      injection hF with e1 e2
      subst e1 e2 hX
      have e : (STree.fork (encT E (.hole v)) (ofTree y) : STree V O)
          = ofTree (.fork (.fork (E.hole v).1 (E.hole v).2) y) := rfl
      rw [e] at hw'
      have := (hw'.free (isFree_ofTree _) (isFree_ofTree _)).2.2 R (fun _ => n) φ
      rwa [fill_ofTree, fill_ofTree] at this
    | call hs => subst hF; simp [isSym] at hs
    | _ => cases hF
  obtain ⟨k', hk'⟩ := (key _ _ hw rfl rfl).disp
  exact hne _ _ _ _ hk' hk rfl

/-- **disp's `f`, `λh. △ h (△ △ (△ △ △)) (△ △ △)`.** The walker as it is reads the
hypothesis at the head and answers `zero`; the patched walker refuses; disp's
evaluator answers `2` on `zero`. Compiled here by `Expr.lam`; disp's own compiler eta-reduces and builds a
smaller tree with the same answers at lower counts (`SymM.disp_compiled_examples`). -/
theorem twoT_walk :
    walk dispEnc Reader.leaky 20 (ofTree twoT) (.hole 0) = some (.leaf, []) ∧
    walk dispEnc Reader.guarded 20 (ofTree twoT) (.hole 0) = none ∧
    EvalDisp twoT .leaf twoD 4 :=
  ⟨by decide, by decide, runDisp_sound 20 _ _ _ _ (by decide)⟩

/-- So the walker as it is is unsound: its run of disp's `f` on a hypothesis
does not stand for the run on `zero`, whatever the pending operations and the
calls mean. -/
theorem leaky_twoT_unsound :
    Walk dispEnc Reader.leaky (ofTree twoT) (.hole 0) .leaf [] ∧
    ∀ (R : Tree → Tree → Tree) φ, ¬ ∃ n,
      EvalDisp (fill R (fun _ => .leaf) φ (ofTree twoT : STree Nat Tree))
        (fill R (fun _ => .leaf) φ (.hole 0 : STree Nat Tree))
        (fill R (fun _ => .leaf) φ (.leaf : STree Nat Tree)) n := by
  refine ⟨walk_sound _ _ 20 _ _ _ _ twoT_walk.1, ?_⟩
  rintro R φ ⟨n, hn⟩
  rw [fill_ofTree] at hn
  obtain ⟨e, _⟩ := hn.det twoT_walk.2.2
  cases e

/-! ## A pending operation read as a triage argument -/

/-- The pending partial application `K h` of the operation `K = △ △`, on a
hypothesis: a schematic stand-in for disp's pending `tree_eq h` (a pending
one-argument operation on a hypothesis), not its actual encoding. -/
def kPending : STree Nat Tree := .op (.stem .leaf) (.hole 0)

/-- **The walker as it is reads a pending operation as a triage argument.** The
first projection `△ (△ △ △) (△ △)` on the pending `K h` answers the tag of its
encoding, `△ (△ △)`; the patched walker refuses; and disp's evaluator answers
`△` on the real value `K n = △ △ n` of every filling. -/
theorem kPending_walk :
    walk dispEnc Reader.leaky 20 (ofTree fstT) kPending = some (ofTree (.stem (.stem .leaf)), []) ∧
    walk dispEnc Reader.guarded 20 (ofTree fstT) kPending = none ∧
    ∀ (σ : Nat → Tree) φ, EvalD fstT (fill dispRes σ φ kPending) .leaf := by
  refine ⟨by decide, by decide, fun σ φ => ?_⟩
  simp only [kPending, fill]
  rw [dispRes_eq (.stem _ _)]
  exact .tfork (.stem _ _) (.k _ _)

/-- **Guarding neutrals is not enough**, in the model with the schematic
encoding `dispEnc`. The walker as it is guards
hypotheses and call answers as triage arguments, and its run of the first
projection on the pending `K h` stands for no filling. So the guard must cover
every kind of stand-in, or the pending operations must be encoded faithfully
(below). -/
theorem leaky_op_unsound :
    Walk dispEnc Reader.leaky (ofTree fstT) kPending (ofTree (.stem (.stem .leaf))) [] ∧
    ∀ (σ : Nat → Tree) φ, ¬ EvalD (fill dispRes σ φ (ofTree fstT)) (fill dispRes σ φ kPending)
      (fill dispRes σ φ (ofTree (.stem (.stem .leaf)))) := by
  refine ⟨walk_sound _ _ 20 _ _ _ _ kPending_walk.1, fun σ φ h => ?_⟩
  rw [fill_ofTree, fill_ofTree] at h
  cases h.det (kPending_walk.2.2 σ φ)

/-! ## Faithful stand-ins -/

/-- A hypothesis is never faithful: its encoding is a fork, and it may be filled by `△`. -/
theorem hole_not_faithful {V O : Type} (E : Enc V O) (R : O → Tree → Tree) (v : V) :
    ¬ Faithful E R (.hole v) := by
  intro h
  have := h (fun _ => .leaf) (fun _ _ => .leaf)
  simp [encT, fill] at this

/-- A call answer is not faithful for every way of answering calls: the call
may answer `△`. With disp's own answers, see `neu_not_faithful` (chains rooted at
a hypothesis); a call of a known function may be faithful. -/
theorem app_not_faithful {V O : Type} (E : Enc V O) (R : O → Tree → Tree)
    (f a : STree V O) : ¬ Faithful E R (.app f a) := by
  intro h
  have := h (fun _ => .leaf) (fun _ _ => .leaf)
  simp [encT, fill] at this

/-- `△ △ (△ △ (… △))`, constant functions nested `n` deep. -/
def kpow : Nat → Tree
  | 0 => .leaf
  | n + 1 => .fork .leaf (kpow n)

/-- A hypothesis (depth `0`), or the answer of a call of one of depth `d` (depth `d + 1`). -/
def neuDepth {V O : Type} : STree V O → Option Nat
  | .hole _ => some 0
  | .app f _ => (neuDepth f).map (· + 1)
  | _ => none

theorem fill_neu {V O : Type} (R : O → Tree → Tree) (D : Nat) :
    ∀ (s : STree V O) (d : Nat), neuDepth s = some d → d ≤ D →
      fill R (fun _ => kpow D) dispRes s = kpow (D - d)
  | .hole _, d, h, _ => by simp [neuDepth] at h; subst h; rfl
  | .app f a, d, h, hd => by
    simp only [neuDepth, Option.map_eq_some_iff] at h
    obtain ⟨d', h', rfl⟩ := h
    simp only [fill]
    rw [fill_neu R D f d' h' (by omega),
      show D - d' = (D - (d' + 1)) + 1 by omega]
    exact dispRes_eq (.k _ _)
  | .leaf, _, h, _ | .stem _, _, h, _ | .fork _ _, _, h, _ | .op _ _, _, h, _ => by
    simp [neuDepth] at h

/-- **No neutral is faithful, even when calls answer as disp does.** A
hypothesis, or the answer of a chain of calls of one, of depth `d`: fill every
hypothesis by `d` nested constant functions, and the neutral is `△`, while its
encoding is a fork. -/
theorem neu_not_faithful {V O : Type} (E : Enc V O) (R : O → Tree → Tree) {s : STree V O}
    {d : Nat} (hs : neuDepth s = some d) :
    fill R (fun _ => kpow d) dispRes (encT E s) ≠ fill R (fun _ => kpow d) dispRes s := by
  rw [fill_neu R d s d hs (Nat.le_refl d), Nat.sub_self]
  simp [encT, fill, kpow]

/-- The schematic `dispEnc` encoding of the pending `K h` is not faithful. -/
theorem kPending_not_faithful : ¬ Faithful dispEnc dispRes kPending := by
  intro h
  have := h (fun _ => .leaf) (fun _ _ => .leaf)
  simp only [kPending, encT, Enc.pair, dispEnc, fill, fill_ofTree] at this
  rw [dispRes_eq (.stem _ _)] at this
  cases this

/-! ### Representing a pending operation by its real closure -/

/-- Put `a` in the hole of a template. -/
def subst {V O : Type} (a : STree V O) : HTree Unit → STree V O
  | .leaf => .leaf
  | .stem u => .stem (subst a u)
  | .fork u v => .fork (subst a u) (subst a v)
  | .hole _ => a

theorem fill_subst {V O : Type} (R : O → Tree → Tree) (σ : V → Tree) (φ : Tree → Tree → Tree)
    (a : STree V O) : ∀ t : HTree Unit,
      fill R σ φ (subst a t) = HTree.fill (fun _ => fill R σ φ a) t
  | .leaf => rfl
  | .stem u => by simp [subst, fill, HTree.fill, fill_subst R σ φ a u]
  | .fork u v => by simp [subst, fill, HTree.fill, fill_subst R σ φ a u, fill_subst R σ φ a v]
  | .hole _ => rfl

/-- The template of the operation `g`: its sealed run on a hole, when that run
answers a fork. Partial application in tree calculus builds a tree around its
argument, and the sealed run finds that tree. -/
def template (fuel : Nat) (g : Tree) : Option (HTree Unit × HTree Unit) :=
  match runH fuel (HTree.ofTree g) (.hole ()) with
  | some (.fork l r, _) => some (l, r)
  | _ => none

/-- The operation `g` has a template. -/
def templated (fuel : Nat) (g : Tree) : Bool := (template fuel g).isSome

/-- Encode pending operations by their templates, the real closure with the
argument inside, where there is one, and as `E` does otherwise. -/
def tmplEnc {V : Type} (fuel : Nat) (E : Enc V Tree) : Enc V Tree :=
  { E with
    op := fun g a =>
      match template fuel g with
      | some (l, r) => (subst a l, subst a r)
      | none => E.op g a }

theorem template_run {fuel : Nat} {g : Tree} {l r : HTree Unit}
    (h : template fuel g = some (l, r)) :
    ∃ k, runH fuel (HTree.ofTree g) (.hole ()) = some (.fork l r, k) := by
  unfold template at h
  split at h
  · rename_i l' r' k hk
    cases h
    exact ⟨k, hk⟩
  · cases h

/-- **A pending operation represented by its real closure is faithful.** If
the operation `g` has a template, then filling its stand-in's encoding gives
`g`'s real value on the filled argument, for every filling. -/
theorem tmpl_faithful {V : Type} (fuel : Nat) (E : Enc V Tree) {g : Tree}
    (hg : templated fuel g = true) : FaithfulOp (tmplEnc fuel E) dispRes g := by
  intro a σ φ
  obtain ⟨⟨l, r⟩, ht⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨k, hk⟩ := template_run ht
  have hrun := runH_fill hk (fun _ => fill dispRes σ φ a)
  rw [HTree.fill_ofTree] at hrun
  simp only [HTree.fill] at hrun
  simp only [encT, Enc.pair, tmplEnc, ht, fill, fill_subst]
  rw [dispRes_eq hrun.evalD]

/-- **The redesign is sound.** Encode pending operations by their templates,
and let the walker read every templated operation, at the head and as a
triage argument, refusing only hypotheses and call answers (and operations
with no template): its runs stand for every filling whose calls answer. -/
theorem redesign_sound {V : Type} (fuel : Nat) (E : Enc V Tree) {f x r : STree V Tree}
    {cs : List (SCall V Tree)}
    (h : Walk (tmplEnc fuel E) (Reader.faithful (templated fuel)) f x r cs)
    (σ : V → Tree) (φ : Tree → Tree → Tree) (hφ : Answers dispRes σ φ cs) :
    ∃ n, EvalDisp (fill dispRes σ φ f) (fill dispRes σ φ x) (fill dispRes σ φ r) n :=
  Walk.faithful_sound (fun _ hg => tmpl_faithful fuel E hg) h σ φ hφ

/-- **The pending `K h`, represented faithfully.** `K` has the template `△ △ h`;
so encoded, the pending `K h` is faithful, and the redesigned walker reads it
and answers `△`, as disp does on every filling. -/
theorem kPending_redesign :
    template 10 (.stem .leaf) = some (.leaf, .hole ()) ∧
    FaithfulOp (tmplEnc 10 dispEnc) dispRes (.stem .leaf) ∧
    walk (tmplEnc 10 dispEnc) (Reader.faithful (templated 10)) 20 (ofTree fstT) kPending
      = some (.leaf, []) :=
  ⟨by decide, tmpl_faithful 10 dispEnc (by decide), by decide⟩

end Tree
end TreeCalculus

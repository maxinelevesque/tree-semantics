/-
# Splitting a hypothesis by its type: narrowing on trees with holes

A sealed run (`EvalH`, `runH`) refuses wherever it would have to inspect a
hole. For a hypothesis of a data type there is an alternative to refusing:
split it into the constructors of its type and go on in each case. disp
encodes `zero` as `△` and `succ n` as `△ △ n`, so at `△ h y x` a hypothesis `h`
of type `Nat` is either `△`, and the head answers `y`, or `△ △ n'`, with `n'` a
fresh hypothesis of type `Nat`, and the head triages on `x`. disp's walker
read the encoding of its placeholder there, a fork, and so checked only the
successor's branch. Here the walker splits by the hole's type, not by its
shape: a hole of type `Nat` is never `△ u` or `△ (△ u) w`. It splits wherever
`EvalH` has no rule: a hole applied, a hole triaged on, a hole at the head of
an applied fork, and the K-discard test on a value that is a hole or has one
at its head. Holes elsewhere stay holes. Each leaf of the resulting decision
tree is a sealed run on refined inputs, so it stands for every filling of its
own holes, at one count.

* `IsNat`, `HTy`, `HTyped`          disp's naturals, the types a hole can carry, and fillings
                                    of the holes that respect their types
* `Pat`, `HTy.sig`, `natSig`, `treeSig`   split signatures: `zero | succ n'`, and the raw
                                    `△ | △ u | △ u w` of all trees
* `sig_cover`, `sig_disjoint`, `sig_sound`   **every tree of a type is an instance of exactly
                                    one pattern of its signature**, and every typed instance is
                                    of the type
* `runB`, `runB_sound`, `runB_stuck`   `runH`, naming the hole it is blocked on; it is blocked
                                    only on a hole of its inputs
* `EvalH.det`, `runB_stuck_no_run`  where `runB` is blocked there is no sealed run, at any fuel
* `runS`, `SLeaf`                   **the splitting walker**, and the leaves of its decision tree:
                                    refinements, types of the holes, result, count
* `runS_sound`, `runS_fill`         **each leaf is a sealed run on the refined inputs**, so it
                                    stands for every filling of its holes, at exactly its count
* `runS_cover`, `runS_unique`, `runS_unique_inst`   **every typed filling is an instance of
                                    exactly one leaf**
* `runS_complete_fill`              every typed filling runs under disp's evaluator as the leaf
                                    it selects, at that leaf's count
* `natPat`, `split_check_sound`, `checkNat`, `checkNat_sound`   **checking `Nat → Nat` branch
                                    by branch**: what `checkNat` accepts maps naturals to naturals
* `sealed_refuses`, `badT_split`, `badHead_split`, `badT_rejected`   disp's `bad` is refused by
                                    the sealed run, splits in two, and fails the check exactly on
                                    `zero`, where it answers a stem
* `twoT_split`                      disp's `f` passes the check, but is not `zero`: on `zero` it
                                    answers `2`
* `zeroT_split`, `zeroT_zero`, `zeroT_treeSig`   `λh. △ h △ △` is refused by the sealed run,
                                    accepted by splitting, and `zero` on every natural; split as
                                    a tree it is not
* `split_free_theorem`, `split_free_inst`   parametricity within a leaf, for every relation
* `RespectsSplit`, `respects_same_branch`, `split_free_depth_one`   **parametricity across a
                                    split**: related naturals take the same branch if the
                                    relation respects the split
* `split_agree_needed`              that condition cannot be dropped
* `head_reads_encoding`             **no encoding of a hypothesis is safe to read at the head**:
                                    for every tree, `zero` or `succ zero` disagrees with it there
* `fork_encoding_unsound`           disp's case: every fork answers as a successor does, and
                                    `zero` answers a stem

Not proved here. Splitting is for holes, hypotheses of a data type that a run
passes around and inspects; the answers of calls, the neutrals of `EvalN` and
`EvalA`, are not split, and a hole applied is split, not called. There are two
types, with fixed signatures. There is no completeness beyond the fuel: `runS`
answers `none` when the fuel runs out in any branch, and splitting need not
end (split as a tree, `λh. △ h △ △` refines a chain of stems without end,
`zeroT_treeSig`); nothing says a function that inspects its hypothesis only
through its constructors gets a finite tree. Nothing says every leaf is taken
by some filling, though `sig_sound` points that way, or that the tree is
minimal. The coverage theorems assume the inputs' holes lie in the context.
Parametricity across branches is proved only for one hole of type `nat` and a
tree of depth one, given as the literal two-leaf answer
(`split_free_depth_one`); the leaf's holes are then filled by `succRel G`, `G`
or `G` on successors. A deeper tree needs related naturals to agree to the
depth of every split on the path (both at least `d`, or equal below `d`), and
that is not proved. `checkNat` accepts only results that are natural patterns
in every branch. Whether disp's walker can split in this way (an `Elim` frame
with the constructor arms, say) is not checked.
-/
import TreeCalculus.Sealing

namespace TreeCalculus
namespace Tree

open HTree

/-! ## Naturals, types, and split signatures -/

/-- disp's naturals: `zero = △`, `succ n = △ △ n`. -/
inductive IsNat : Tree → Prop where
  | zero : IsNat .leaf
  | succ {n : Tree} : IsNat n → IsNat (.fork .leaf n)

/-- disp's naturals, as a test. -/
def isNatB : Tree → Bool
  | .leaf => true
  | .fork .leaf n => isNatB n
  | _ => false

/-- The test decides `IsNat`. -/
theorem isNatB_iff : ∀ {t : Tree}, isNatB t = true ↔ IsNat t
  | .leaf => by simp [isNatB, IsNat.zero]
  | .stem _ => by simp [isNatB]; intro h; cases h
  | .fork .leaf n => by
    simp only [isNatB]
    rw [isNatB_iff]
    exact ⟨IsNat.succ, fun h => by cases h; assumption⟩
  | .fork (.stem _) _ => by simp [isNatB]; intro h; cases h
  | .fork (.fork _ _) _ => by simp [isNatB]; intro h; cases h

instance : DecidablePred IsNat := fun _ => decidable_of_iff _ isNatB_iff

/-- The types a hole can carry: disp's naturals, or any tree. -/
inductive HTy where
  | nat
  | tree
  deriving DecidableEq, Repr

/-- The trees of a type. -/
def HTy.Mem : HTy → Tree → Prop
  | .nat, t => IsNat t
  | .tree, _ => True

/-- The type of hole `v` in the context `Γ`, which lists the types of the
holes `0, 1, …`; a hole beyond the list ranges over all trees. -/
def tyAt : List HTy → Nat → HTy
  | [], _ => .tree
  | T :: _, 0 => T
  | _ :: Γ, v + 1 => tyAt Γ v

theorem tyAt_append_lt : ∀ (Γ Δ : List HTy) (v : Nat), v < Γ.length →
    tyAt (Γ ++ Δ) v = tyAt Γ v
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: Γ, Δ, v + 1, h => tyAt_append_lt Γ Δ v (by simp at h; omega)

theorem tyAt_append_add : ∀ (Γ Δ : List HTy) (i : Nat), tyAt (Γ ++ Δ) (Γ.length + i) = tyAt Δ i
  | [], _, _ => by simp
  | _ :: Γ, Δ, i => by
    rw [show (List.length (_ :: Γ)) + i = (Γ.length + i) + 1 by simp; omega]
    exact tyAt_append_add Γ Δ i

/-- A filling of the holes that respects their types. -/
def HTyped (Γ : List HTy) (σ : Nat → Tree) : Prop := ∀ v, (tyAt Γ v).Mem (σ v)

/-- A pattern for a split: a tree with holes `0, …, m - 1`, where hole `i`
ranges over the type `tys[i]`. -/
structure Pat where
  tys : List HTy
  shape : HTree Nat
  deriving DecidableEq

/-- The holes of a tree, left to right, with repetitions. -/
def HTree.holes {V : Type} : HTree V → List V
  | .leaf => []
  | .stem u => holes u
  | .fork u w => holes u ++ holes w
  | .hole v => [v]

/-- A pattern is linear and names its holes `0, …, m - 1` from left to right. -/
def Pat.WF (p : Pat) : Prop := p.shape.holes = List.range p.tys.length

/-- The split signature of a type: the constructor patterns its trees are
split into. A natural is `zero` or `succ n'` with `n'` again a natural; a tree is
`△`, `△ u` or `△ u w`, with `u`, `w` any trees. -/
def HTy.sig : HTy → List Pat
  | .nat => [⟨[], .leaf⟩, ⟨[.nat], .fork .leaf (.hole 0)⟩]
  | .tree => [⟨[], .leaf⟩, ⟨[.tree], .stem (.hole 0)⟩,
      ⟨[.tree, .tree], .fork (.hole 0) (.hole 1)⟩]

/-- The signature of disp's naturals. -/
abbrev natSig : List Pat := HTy.sig .nat
/-- The raw signature of trees. -/
abbrev treeSig : List Pat := HTy.sig .tree

/-- The patterns of the signatures are linear, their holes named in order. -/
theorem sig_wf : ∀ (T : HTy), ∀ p ∈ T.sig, p.WF := by
  intro T p hp
  cases T <;> simp only [HTy.sig, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;> rfl

theorem htyped_nil (τ : Nat → Tree) : HTyped [] τ := fun _ => trivial

/-- **Every tree of a type is an instance of a pattern of its signature**, with
the pattern's holes filled by trees of their types. -/
theorem sig_cover : ∀ (T : HTy) (t : Tree), T.Mem t →
    ∃ p ∈ T.sig, ∃ τ, HTyped p.tys τ ∧ t = fill τ p.shape
  | .nat, _, .zero => ⟨_, List.mem_cons_self .., fun _ => .leaf, htyped_nil _, rfl⟩
  | .nat, _, .succ (n := n) h =>
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ => n,
      fun v => by cases v <;> first | exact h | trivial, rfl⟩
  | .tree, .leaf, _ => ⟨_, List.mem_cons_self .., fun _ => .leaf, htyped_nil _, rfl⟩
  | .tree, .stem u, _ =>
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ => u, fun v => by
      match v with | 0 => trivial | _ + 1 => trivial, rfl⟩
  | .tree, .fork u w, _ =>
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      fun i => if i = 0 then u else w, fun v => by
        match v with | 0 => trivial | 1 => trivial | _ + 2 => trivial, rfl⟩

/-- **The patterns of a signature do not overlap**: no tree is an instance of
two of them, whatever fills the holes. -/
theorem sig_disjoint : ∀ (T : HTy) {p q : Pat}, p ∈ T.sig → q ∈ T.sig →
    ∀ {τ τ' : Nat → Tree}, fill τ p.shape = fill τ' q.shape → p = q := by
  intro T p q hp hq τ τ' h
  cases T <;> simp only [HTy.sig, List.mem_cons, List.not_mem_nil, or_false] at hp hq <;>
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    simp_all [fill]

/-- And every instance of a pattern, holes filled by their types, is of the type. -/
theorem sig_sound : ∀ (T : HTy) {p : Pat}, p ∈ T.sig → ∀ {τ}, HTyped p.tys τ →
    T.Mem (fill τ p.shape) := by
  intro T p hp τ hτ
  cases T <;> simp only [HTy.sig, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;> simp [fill, HTy.Mem]
  · exact .zero
  · exact .succ (hτ 0)

/-! ## Refinements -/

namespace HTree
variable {V W : Type}

/-- Replace each hole `v` by the tree `ρ v`. -/
def bind (ρ : V → HTree W) : HTree V → HTree W
  | .leaf => .leaf
  | .stem u => .stem (bind ρ u)
  | .fork u w => .fork (bind ρ u) (bind ρ w)
  | .hole v => ρ v

theorem fill_bind (σ : W → Tree) (ρ : V → HTree W) :
    ∀ t : HTree V, fill σ (bind ρ t) = fill (fun v => fill σ (ρ v)) t
  | .leaf => rfl
  | .stem u => by simp [bind, fill, fill_bind σ ρ u]
  | .fork u w => by simp [bind, fill, fill_bind σ ρ u, fill_bind σ ρ w]
  | .hole _ => rfl

theorem bind_bind {X : Type} (ρ : V → HTree W) (ρ' : W → HTree X) :
    ∀ t : HTree V, bind ρ' (bind ρ t) = bind (fun v => bind ρ' (ρ v)) t
  | .leaf => rfl
  | .stem u => by simp [bind, bind_bind ρ ρ' u]
  | .fork u w => by simp [bind, bind_bind ρ ρ' u, bind_bind ρ ρ' w]
  | .hole _ => rfl

theorem bind_hole : ∀ t : HTree V, bind (fun v => .hole v) t = t
  | .leaf => rfl
  | .stem u => by simp [bind, bind_hole u]
  | .fork u w => by simp [bind, bind_hole u, bind_hole w]
  | .hole _ => rfl

theorem mem_holes_bind {ρ : V → HTree W} {x : W} :
    ∀ {t : HTree V}, x ∈ holes (bind ρ t) → ∃ v ∈ holes t, x ∈ holes (ρ v)
  | .leaf, h => by simp [bind, holes] at h
  | .stem u, h => mem_holes_bind (t := u) h
  | .fork u w, h => by
    simp only [bind, holes, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨v, hv, hx⟩ := mem_holes_bind h; exact ⟨v, .inl hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := mem_holes_bind h; exact ⟨v, .inr hv, hx⟩
  | .hole v, h => ⟨v, by simp [holes], h⟩

/-- Fillings that agree on the holes of `t` fill it the same way. -/
theorem fill_congr {σ σ' : V → Tree} :
    ∀ {t : HTree V}, (∀ v ∈ holes t, σ v = σ' v) → fill σ t = fill σ' t
  | .leaf, _ => rfl
  | .stem u, h => by simp only [fill, fill_congr (t := u) h]
  | .fork u w, h => by
    simp only [holes, List.mem_append] at h
    simp only [fill, fill_congr (t := u) (fun v hv => h v (.inl hv)),
      fill_congr (t := w) (fun v hv => h v (.inr hv))]
  | .hole v, h => h v (by simp [holes])

/-- Two fillings that fill `t` the same way agree on its holes. -/
theorem fill_eq_at {σ σ' : V → Tree} {v : V} :
    ∀ {t : HTree V}, fill σ t = fill σ' t → v ∈ holes t → σ v = σ' v
  | .leaf, _, h => by simp [holes] at h
  | .stem u, e, h => fill_eq_at (t := u) (by simpa [fill] using e) h
  | .fork u w, e, h => by
    simp only [fill, Tree.fork.injEq] at e
    simp only [holes, List.mem_append] at h
    rcases h with h | h
    · exact fill_eq_at e.1 h
    · exact fill_eq_at e.2 h
  | .hole _, e, h => by simp [holes] at h; subst h; exact e

theorem holes_ofTree : ∀ t : Tree, holes (ofTree t : HTree V) = []
  | .leaf => rfl
  | .stem u => holes_ofTree u
  | .fork u w => by simp [ofTree, holes, holes_ofTree u, holes_ofTree w]

/-- Every hole of `t` is below `k`. -/
def Scoped (k : Nat) (t : HTree Nat) : Prop := ∀ v ∈ holes t, v < k

/-- Rename the holes of a pattern to `k, k + 1, …`. -/
def shift (k : Nat) : HTree Nat → HTree Nat := bind fun i => .hole (k + i)

/-- Replace the hole `v` by `p`. -/
def subst1 (v : Nat) (p : HTree Nat) : HTree Nat → HTree Nat :=
  bind fun w => if w = v then p else .hole w

/-- Apply a list of single-hole refinements, first to last. -/
def substL : List (Nat × HTree Nat) → HTree Nat → HTree Nat
  | [], t => t
  | (v, p) :: s, t => substL s (subst1 v p t)

theorem substL_eq_bind : ∀ (s : List (Nat × HTree Nat)) (t : HTree Nat),
    substL s t = bind (fun u => substL s (.hole u)) t
  | [], t => (bind_hole t).symm
  | (v, p) :: s, t => by
    simp only [substL, subst1, bind]
    rw [substL_eq_bind s, bind_bind]
    congr 1; funext u; exact (substL_eq_bind s _).symm

/-- Filling a refined tree is filling the tree with the refined holes filled. -/
theorem fill_substL (τ : Nat → Tree) (s : List (Nat × HTree Nat)) (t : HTree Nat) :
    fill τ (substL s t) = fill (fun u => fill τ (substL s (.hole u))) t := by
  rw [substL_eq_bind, fill_bind]

end HTree

/-! ## A run that names the hole it is blocked on -/

/-- What a run on trees with holes ends in: a result and its count, a hole it
would have to inspect, or no more fuel. -/
inductive Blk where
  | done (r : HTree Nat) (n : Nat)
  | stuck (v : Nat)
  | fail
  deriving DecidableEq

/-- What the K-discard test can say about a value with holes. -/
inductive KT where
  | isK (w : HTree Nat)
  | notK
  | blocked (v : Nat)

/-- The K-discard test on a value with holes: a constant function `△ △ w`,
certainly not one, or blocked on the hole at its head. -/
def kTest : HTree Nat → KT
  | .fork .leaf w => .isK w
  | .fork (.hole v) _ => .blocked v
  | .hole v => .blocked v
  | .leaf => .notK
  | .stem _ => .notK
  | .fork (.stem _) _ => .notK
  | .fork (.fork _ _) _ => .notK

theorem kTest_notK : ∀ {t : HTree Nat}, kTest t = .notK → NotK t
  | .leaf, _ | .stem _, _ | .fork (.stem _) _, _ | .fork (.fork _ _) _, _ => rfl

theorem kTest_blocked : ∀ {t : HTree Nat} {v : Nat}, kTest t = .blocked v → v ∈ holes t
  | .fork (.hole _) _, _, h => by simp [kTest] at h; simp [holes, h]
  | .hole _, _, h => by simp [kTest] at h; simp [holes, h]

/-- `runH`, except that where `EvalH` has no rule it names the hole it would
have to inspect: a hole applied, a hole triaged on, a hole at the head of an
applied fork, or a hole at the head of a value the K-discard tests. -/
def runB : Nat → HTree Nat → HTree Nat → Blk
  | 0, _, _ => .fail
  | _ + 1, .leaf, z => .done (.stem z) 0
  | _ + 1, .stem u, z => .done (.fork u z) 0
  | _ + 1, .fork .leaf y, _ => .done y 1
  | n + 1, .fork (.stem x) y, z =>
    match runB n x z with
    | .done xz n1 =>
      match kTest xz with
      | .isK w => .done w (kcH x n1 + 1)
      | .blocked v => .stuck v
      | .notK =>
        match runB n y z with
        | .done yz n2 =>
          match runB n xz yz with
          | .done r n3 => .done r (kcH x n1 + kcH y n2 + n3 + 1)
          | .stuck v => .stuck v
          | .fail => .fail
        | .stuck v => .stuck v
        | .fail => .fail
    | .stuck v => .stuck v
    | .fail => .fail
  | _ + 1, .fork (.fork w _) _, .leaf => .done w 1
  | n + 1, .fork (.fork _ x) _, .stem u =>
    match runB n x u with
    | .done r k => .done r (k + 1)
    | .stuck v => .stuck v
    | .fail => .fail
  | n + 1, .fork (.fork _ _) y, .fork u v =>
    match runB n y u with
    | .done yu n1 =>
      match runB n yu v with
      | .done r n2 => .done r (n1 + n2 + 1)
      | .stuck v => .stuck v
      | .fail => .fail
    | .stuck v => .stuck v
    | .fail => .fail
  | _ + 1, .fork (.fork _ _) _, .hole v => .stuck v
  | _ + 1, .fork (.hole v) _, _ => .stuck v
  | _ + 1, .hole v, _ => .stuck v

theorem kTest_isK : ∀ {t w : HTree Nat}, kTest t = .isK w → t = .fork .leaf w
  | .fork .leaf _, _, h => by simp [kTest] at h; rw [h]
  | .leaf, _, h | .stem _, _, h | .fork (.stem _) _, _, h | .fork (.fork _ _) _, _, h
  | .fork (.hole _) _, _, h | .hole _, _, h => by simp [kTest] at h

/-- A sealed run makes no holes: every hole of the result is a hole of the inputs. -/
theorem EvalH.holes_sub {a b r : HTree Nat} {n : Nat} (h : EvalH a b r n) :
    ∀ v ∈ holes r, v ∈ holes a ∨ v ∈ holes b := by
  induction h with
  | leaf z => intro v hv; exact .inr hv
  | stem u z => intro v hv; simpa [holes] using hv
  | k y z => intro v hv; exact .inl (by simp [holes, hv])
  | sk _ ih =>
    intro v hv
    rcases ih v (by simp [holes, hv]) with h | h
    · exact .inl (by simp [holes, h])
    · exact .inr h
  | s _ _ _ _ ih1 ih2 ih3 =>
    intro v hv
    rcases ih3 v hv with h | h
    · rcases ih1 v h with h | h
      · exact .inl (by simp [holes, h])
      · exact .inr h
    · rcases ih2 v h with h | h
      · exact .inl (by simp [holes, h])
      · exact .inr h
  | tleaf w x y => intro v hv; exact .inl (by simp [holes, hv])
  | tstem _ ih =>
    intro v hv
    rcases ih v hv with h | h
    · exact .inl (by simp [holes, h])
    · exact .inr (by simpa [holes] using h)
  | tfork _ _ ih1 ih2 =>
    intro v hv
    rcases ih2 v hv with h | h
    · rcases ih1 v h with h | h
      · exact .inl (by simp [holes, h])
      · exact .inr (by simp [holes, h])
    · exact .inr (by simp [holes, h])

/-- **What `runB` finds is a sealed run.** -/
theorem runB_sound : ∀ (n : Nat) (a b r : HTree Nat) (k : Nat),
    runB n a b = .done r k → EvalH a b r k := by
  intro n
  induction n with
  | zero => intro a b r k h; simp [runB] at h
  | succ n ih =>
    intro a b r k h
    match a, b with
    | .leaf, z => simp [runB] at h; obtain ⟨rfl, rfl⟩ := h; exact .leaf z
    | .stem u, z => simp [runB] at h; obtain ⟨rfl, rfl⟩ := h; exact .stem u z
    | .fork .leaf y, z => simp [runB] at h; obtain ⟨rfl, rfl⟩ := h; exact .k y z
    | .fork (.stem x) y, z =>
      simp only [runB] at h
      rcases hx : runB n x z with ⟨xz, n1⟩ | v | _ <;> simp only [hx, reduceCtorEq] at h
      rcases hk : kTest xz with w | _ | v <;> simp only [hk, reduceCtorEq] at h
      · simp only [Blk.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [kTest_isK hk] at hx
        exact .sk (ih _ _ _ _ hx)
      · rcases hy : runB n y z with ⟨yz, n2⟩ | v | _ <;> simp only [hy, reduceCtorEq] at h
        rcases h3 : runB n xz yz with ⟨r', n3⟩ | v | _ <;> simp only [h3, reduceCtorEq] at h
        simp only [Blk.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .s (ih _ _ _ _ hx) (kTest_notK hk) (ih _ _ _ _ hy) (ih _ _ _ _ h3)
    | .fork (.fork w x) y, .leaf =>
      simp [runB] at h; obtain ⟨rfl, rfl⟩ := h; exact .tleaf w x y
    | .fork (.fork w x) y, .stem u =>
      simp only [runB] at h
      rcases hx : runB n x u with ⟨r', k'⟩ | v | _ <;> simp only [hx, reduceCtorEq] at h
      simp only [Blk.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .tstem (ih _ _ _ _ hx)
    | .fork (.fork w x) y, .fork u v =>
      simp only [runB] at h
      rcases hy : runB n y u with ⟨yu, n1⟩ | v | _ <;> simp only [hy, reduceCtorEq] at h
      rcases h2 : runB n yu v with ⟨r', n2⟩ | v | _ <;> simp only [h2, reduceCtorEq] at h
      simp only [Blk.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .tfork (ih _ _ _ _ hy) (ih _ _ _ _ h2)
    | .fork (.fork _ _) _, .hole _ => simp [runB] at h
    | .fork (.hole _) _, _ => simp [runB] at h
    | .hole _, _ => simp [runB] at h

/-- **`runB` is blocked only on a hole of its inputs.** -/
theorem runB_stuck : ∀ (n : Nat) (a b : HTree Nat) (v : Nat),
    runB n a b = .stuck v → v ∈ holes a ∨ v ∈ holes b := by
  intro n
  induction n with
  | zero => intro a b v h; simp [runB] at h
  | succ n ih =>
    intro a b v h
    match a, b with
    | .leaf, z | .stem u, z | .fork .leaf y, z => simp [runB] at h
    | .fork (.stem x) y, z =>
      simp only [runB] at h
      rcases hx : runB n x z with ⟨xz, n1⟩ | v' | _ <;> simp only [hx, reduceCtorEq] at h
      · rcases hk : kTest xz with w | _ | v' <;> simp only [hk, reduceCtorEq] at h
        · rcases hy : runB n y z with ⟨yz, n2⟩ | v' | _ <;> simp only [hy, reduceCtorEq] at h
          · rcases h3 : runB n xz yz with ⟨r', n3⟩ | v' | _ <;> simp only [h3, reduceCtorEq] at h
            simp only [Blk.stuck.injEq] at h
            subst h
            rcases ih _ _ _ h3 with h | h
            · rcases (runB_sound _ _ _ _ _ hx).holes_sub _ h with h | h
              · exact .inl (by simp [holes, h])
              · exact .inr h
            · rcases (runB_sound _ _ _ _ _ hy).holes_sub _ h with h | h
              · exact .inl (by simp [holes, h])
              · exact .inr h
          · simp only [Blk.stuck.injEq] at h
            subst h
            rcases ih _ _ _ hy with h | h
            · exact .inl (by simp [holes, h])
            · exact .inr h
        · simp only [Blk.stuck.injEq] at h
          subst h
          rcases (runB_sound _ _ _ _ _ hx).holes_sub _ (kTest_blocked hk) with h | h
          · exact .inl (by simp [holes, h])
          · exact .inr h
      · simp only [Blk.stuck.injEq] at h
        subst h
        rcases ih _ _ _ hx with h | h
        · exact .inl (by simp [holes, h])
        · exact .inr h
    | .fork (.fork w x) y, .leaf => simp [runB] at h
    | .fork (.fork w x) y, .stem u =>
      simp only [runB] at h
      rcases hx : runB n x u with ⟨r', k'⟩ | v' | _ <;> simp only [hx, reduceCtorEq] at h
      simp only [Blk.stuck.injEq] at h
      subst h
      rcases ih _ _ _ hx with h | h
      · exact .inl (by simp [holes, h])
      · exact .inr (by simpa [holes] using h)
    | .fork (.fork w x) y, .fork u u' =>
      simp only [runB] at h
      rcases hy : runB n y u with ⟨yu, n1⟩ | v' | _ <;> simp only [hy, reduceCtorEq] at h
      · rcases h2 : runB n yu u' with ⟨r', n2⟩ | v' | _ <;> simp only [h2, reduceCtorEq] at h
        simp only [Blk.stuck.injEq] at h
        subst h
        rcases ih _ _ _ h2 with h | h
        · rcases (runB_sound _ _ _ _ _ hy).holes_sub _ h with h | h
          · exact .inl (by simp [holes, h])
          · exact .inr (by simp [holes, h])
        · exact .inr (by simp [holes, h])
      · simp only [Blk.stuck.injEq] at h
        subst h
        rcases ih _ _ _ hy with h | h
        · exact .inl (by simp [holes, h])
        · exact .inr (by simp [holes, h])
    | .fork (.fork _ _) _, .hole _ => simp [runB] at h; exact .inr (by simp [holes, h])
    | .fork (.hole _) _, _ => simp [runB] at h; exact .inl (by simp [holes, h])
    | .hole _, _ => simp [runB] at h; exact .inl (by simp [holes, h])

/-- A sealed run is determined, with its count. -/
theorem EvalH.det {V : Type} {a b r r' : HTree V} {n m : Nat} (h : EvalH a b r n)
    (h' : EvalH a b r' m) : r = r' ∧ n = m := by
  induction h generalizing r' m with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | sk _ ih =>
    cases h' with
    | sk h1 =>
      obtain ⟨e, e'⟩ := ih h1
      cases e; cases e'
      exact ⟨rfl, rfl⟩
    | s h1 hne _ _ => obtain ⟨rfl, _⟩ := ih h1; simp [NotK, notKb] at hne
  | s _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => obtain ⟨rfl, _⟩ := ih1 h1; simp [NotK, notKb] at hne
    | s h1 _ h2 h3 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      obtain ⟨e2, f2⟩ := ih2 h2
      subst e1 e2 f1 f2
      obtain ⟨e3, f3⟩ := ih3 h3
      exact ⟨e3, by omega⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 => obtain ⟨e, f⟩ := ih h1; exact ⟨e, by omega⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      subst e1 f1
      obtain ⟨e2, f2⟩ := ih2 h2
      exact ⟨e2, by omega⟩

/-- **Where `runB` is blocked, there is no sealed run**, at any fuel: the
refusal is `EvalH`'s, not the fuel's. -/
theorem runB_stuck_no_run : ∀ (n : Nat) (a b : HTree Nat) (v : Nat),
    runB n a b = .stuck v → ∀ r k, ¬ EvalH a b r k := by
  intro n
  induction n with
  | zero => intro a b v h; simp [runB] at h
  | succ n ih =>
    intro a b v h r k hr
    match a, b with
    | .leaf, z | .stem u, z | .fork .leaf y, z => simp [runB] at h
    | .fork (.stem x) y, z =>
      simp only [runB] at h
      rcases hx : runB n x z with ⟨xz, n1⟩ | v' | _ <;> simp only [hx, reduceCtorEq] at h
      · have ex := runB_sound _ _ _ _ _ hx
        rcases hk : kTest xz with w | _ | v' <;> simp only [hk, reduceCtorEq] at h
        · rcases hy : runB n y z with ⟨yz, n2⟩ | v' | _ <;> simp only [hy, reduceCtorEq] at h
          · rcases h3 : runB n xz yz with ⟨r', n3⟩ | v' | _ <;> simp only [h3, reduceCtorEq] at h
            cases hr with
            | sk h1 =>
              obtain ⟨rfl, _⟩ := ex.det h1
              simp [kTest] at hk
            | s h1 _ h2 h4 =>
              obtain ⟨rfl, rfl⟩ := ex.det h1
              obtain ⟨rfl, rfl⟩ := (runB_sound _ _ _ _ _ hy).det h2
              exact ih _ _ _ h3 _ _ h4
          · cases hr with
            | sk h1 =>
              obtain ⟨rfl, _⟩ := ex.det h1
              simp [kTest] at hk
            | s _ _ h2 _ => exact ih _ _ _ hy _ _ h2
        · cases hr with
          | sk h1 =>
            obtain ⟨rfl, _⟩ := ex.det h1
            simp [kTest] at hk
          | s h1 hne _ _ =>
            obtain ⟨rfl, rfl⟩ := ex.det h1
            match xz, hk, hne with
            | .fork (.hole _) _, _, hne => simp [NotK, notKb] at hne
            | .hole _, _, hne => simp [NotK, notKb] at hne
      · cases hr with
        | sk h1 => exact ih _ _ _ hx _ _ h1
        | s h1 _ _ _ => exact ih _ _ _ hx _ _ h1
    | .fork (.fork w x) y, .leaf => simp [runB] at h
    | .fork (.fork w x) y, .stem u =>
      simp only [runB] at h
      rcases hx : runB n x u with ⟨r', k'⟩ | v' | _ <;> simp only [hx, reduceCtorEq] at h
      cases hr with
      | tstem h1 => exact ih _ _ _ hx _ _ h1
    | .fork (.fork w x) y, .fork u u' =>
      simp only [runB] at h
      rcases hy : runB n y u with ⟨yu, n1⟩ | v' | _ <;> simp only [hy, reduceCtorEq] at h
      · rcases h2 : runB n yu u' with ⟨r', n2⟩ | v' | _ <;> simp only [h2, reduceCtorEq] at h
        cases hr with
        | tfork h1 h3 =>
          obtain ⟨rfl, rfl⟩ := (runB_sound _ _ _ _ _ hy).det h1
          exact ih _ _ _ h2 _ _ h3
      · cases hr with
        | tfork h1 _ => exact ih _ _ _ hy _ _ h1
    | .fork (.fork _ _) _, .hole _ => cases hr
    | .fork (.hole _) _, _ => cases hr
    | .hole _, _ => cases hr

/-! ## The splitting walker -/

/-- A leaf of a split run: the refinements taken on the way, first to last, the
types of the holes after them, and the result and count of the run on the
refined inputs. -/
structure SLeaf where
  steps : List (Nat × HTree Nat)
  ctx : List HTy
  res : HTree Nat
  cost : Nat
  deriving DecidableEq

/-- Put a refinement in front of a leaf's. -/
def SLeaf.pre (s : Nat × HTree Nat) (L : SLeaf) : SLeaf := { L with steps := s :: L.steps }

/-- Split the hole `v` by the patterns `ps`, the pattern's holes renamed to
fresh holes after those of `Γ`, and run `go` on each refined input. -/
def splitAll (go : List HTy → HTree Nat → HTree Nat → Option (List SLeaf))
    (Γ : List HTy) (v : Nat) (a b : HTree Nat) : List Pat → Option (List SLeaf)
  | [] => some []
  | p :: ps =>
    let q := shift Γ.length p.shape
    match go (Γ ++ p.tys) (subst1 v q a) (subst1 v q b), splitAll go Γ v a b ps with
    | some L1, some L2 => some (L1.map (SLeaf.pre (v, q)) ++ L2)
    | _, _ => none

/-- **The splitting walker.** Run `a b`, where the holes `0, …` carry the types
listed in `Γ`. Where the run would have to inspect a hole `v`, split `v` into
the patterns of its type's signature, each with fresh holes of their declared
types, and go on in each case. The answer, if the fuel suffices for every
case, is the list of the leaves of the resulting decision tree. The inputs'
holes must lie in the context (`Scoped Γ.length`, as the theorems below assume):
fresh holes are numbered from `Γ.length` on, so a hole of the inputs outside
the context could be captured by a split. -/
def runS : Nat → List HTy → HTree Nat → HTree Nat → Option (List SLeaf)
  | 0, _, _, _ => none
  | n + 1, Γ, a, b =>
    match runB (n + 1) a b with
    | .done r k => some [⟨[], Γ, r, k⟩]
    | .stuck v => splitAll (runS n) Γ v a b (tyAt Γ v).sig
    | .fail => none

/-- Each leaf of a split comes from the run on the input refined by one pattern. -/
theorem splitAll_mem {go : List HTy → HTree Nat → HTree Nat → Option (List SLeaf)}
    {Γ : List HTy} {v : Nat} {a b : HTree Nat} :
    ∀ {ps : List Pat} {Ls : List SLeaf}, splitAll go Γ v a b ps = some Ls → ∀ L ∈ Ls,
      ∃ p ∈ ps, ∃ Ls', go (Γ ++ p.tys) (subst1 v (shift Γ.length p.shape) a)
        (subst1 v (shift Γ.length p.shape) b) = some Ls' ∧
        ∃ L' ∈ Ls', L = L'.pre (v, shift Γ.length p.shape)
  | [], _, h, L, hL => by simp [splitAll] at h; subst h; simp at hL
  | p :: ps, Ls, h, L, hL => by
    simp only [splitAll] at h
    rcases h1 : go (Γ ++ p.tys) (subst1 v (shift Γ.length p.shape) a)
      (subst1 v (shift Γ.length p.shape) b) with _ | L1 <;>
    rcases h2 : splitAll go Γ v a b ps with _ | L2 <;> simp only [h1, h2, reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
      exact ⟨p, List.mem_cons_self .., L1, h1, L', hL', rfl⟩
    · obtain ⟨q, hq, rest⟩ := splitAll_mem h2 L hL
      exact ⟨q, List.mem_cons_of_mem _ hq, rest⟩

/-- The run on each pattern's refined input answers, and its leaves are among the split's. -/
theorem splitAll_all {go : List HTy → HTree Nat → HTree Nat → Option (List SLeaf)}
    {Γ : List HTy} {v : Nat} {a b : HTree Nat} :
    ∀ {ps : List Pat} {Ls : List SLeaf}, splitAll go Γ v a b ps = some Ls → ∀ p ∈ ps,
      ∃ Ls', go (Γ ++ p.tys) (subst1 v (shift Γ.length p.shape) a)
        (subst1 v (shift Γ.length p.shape) b) = some Ls' ∧
        ∀ L' ∈ Ls', L'.pre (v, shift Γ.length p.shape) ∈ Ls
  | [], _, _, p, hp => by simp at hp
  | p :: ps, Ls, h, q, hq => by
    simp only [splitAll] at h
    rcases h1 : go (Γ ++ p.tys) (subst1 v (shift Γ.length p.shape) a)
      (subst1 v (shift Γ.length p.shape) b) with _ | L1 <;>
    rcases h2 : splitAll go Γ v a b ps with _ | L2 <;> simp only [h1, h2, reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨L1, h1, fun L' hL' => List.mem_append_left _ (List.mem_map_of_mem hL')⟩
    · obtain ⟨Ls', h', hin⟩ := splitAll_all h2 q hq
      exact ⟨Ls', h', fun L' hL' => List.mem_append_right _ (hin L' hL')⟩

/-- What `runS` says when it splits: its leaves are the leaves of the runs on
the refined inputs, one for each pattern of the blocked hole's type, each with
the refinement in front. -/
theorem runS_split {n : Nat} {Γ : List HTy} {a b : HTree Nat} {v : Nat}
    (hB : runB (n + 1) a b = .stuck v) :
    runS (n + 1) Γ a b = splitAll (runS n) Γ v a b (tyAt Γ v).sig := by
  simp only [runS, hB]

/-- **Soundness, branch by branch.** Each leaf is a sealed run on the inputs
refined by its refinements. -/
theorem runS_sound : ∀ (n : Nat) (Γ : List HTy) (a b : HTree Nat) (Ls : List SLeaf),
    runS n Γ a b = some Ls → ∀ L ∈ Ls,
      EvalH (substL L.steps a) (substL L.steps b) L.res L.cost := by
  intro n
  induction n with
  | zero => intro Γ a b Ls h; simp [runS] at h
  | succ n ih =>
    intro Γ a b Ls h L hL
    rcases hB : runB (n + 1) a b with ⟨r, k⟩ | v | _
    · simp only [runS, hB, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hL
      subst hL
      exact runB_sound _ _ _ _ _ hB
    · rw [runS_split hB] at h
      obtain ⟨p, _, Ls', h', L', hL', rfl⟩ := splitAll_mem h L hL
      exact ih _ _ _ _ h' L' hL'
    · simp [runS, hB] at h

/-- **One leaf stands for every filling of its refined inputs**: disp's
evaluator runs on them to the leaf's result, filled, at exactly the leaf's count. -/
theorem runS_fill {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) {L : SLeaf} (hL : L ∈ Ls) (τ : Nat → Tree) :
    EvalDisp (fill τ (substL L.steps a)) (fill τ (substL L.steps b)) (fill τ L.res) L.cost :=
  (runS_sound n Γ a b Ls h L hL).fill τ

/-! ## Coverage -/

/-- The filling `σ` of the holes below `k` is an instance of the leaf `L` by a
filling `τ` of the leaf's holes that respects their types: `σ` is `τ` after the
leaf's refinements. -/
def SLeaf.Inst (k : Nat) (σ : Nat → Tree) (L : SLeaf) (τ : Nat → Tree) : Prop :=
  HTyped L.ctx τ ∧ ∀ v < k, σ v = fill τ (substL L.steps (.hole v))

theorem scoped_shift {p : Pat} (hp : p.WF) (k : Nat) :
    Scoped (k + p.tys.length) (shift k p.shape) := by
  intro u hu
  obtain ⟨i, hi, hu⟩ := mem_holes_bind hu
  rw [hp, List.mem_range] at hi
  simp only [holes, List.mem_singleton] at hu
  omega

theorem scoped_subst1 {k : Nat} {v : Nat} {q a : HTree Nat} (ha : Scoped k a) (hq : Scoped k q) :
    Scoped k (subst1 v q a) := by
  intro u hu
  obtain ⟨w, hw, hu⟩ := mem_holes_bind hu
  by_cases e : w = v
  · simp only [e, ↓reduceIte] at hu; exact hq u hu
  · simp only [e, ↓reduceIte, holes, List.mem_singleton] at hu; subst hu; exact ha _ hw

theorem scoped_mono {k m : Nat} {a : HTree Nat} (ha : Scoped k a) (h : k ≤ m) : Scoped m a :=
  fun v hv => Nat.lt_of_lt_of_le (ha v hv) h

/-- An instance fills the inputs as the leaf's refined inputs are filled. -/
theorem SLeaf.Inst.fill_eq {k : Nat} {σ τ : Nat → Tree} {L : SLeaf} (h : L.Inst k σ τ)
    {a : HTree Nat} (ha : Scoped k a) : fill σ a = fill τ (substL L.steps a) := by
  rw [fill_substL]
  exact fill_congr fun v hv => h.2 v (ha v hv)

/-- **Coverage.** Every filling of the holes that respects their types is an
instance of a leaf. -/
theorem runS_cover : ∀ (n : Nat) (Γ : List HTy) (a b : HTree Nat) (Ls : List SLeaf),
    runS n Γ a b = some Ls → Scoped Γ.length a → Scoped Γ.length b →
    ∀ σ, HTyped Γ σ → ∃ L ∈ Ls, ∃ τ, L.Inst Γ.length σ τ := by
  intro n
  induction n with
  | zero => intro Γ a b Ls h; simp [runS] at h
  | succ n ih =>
    intro Γ a b Ls h ha hb σ hσ
    rcases hB : runB (n + 1) a b with ⟨r, k⟩ | v | _
    · simp only [runS, hB, Option.some.injEq] at h
      subst h
      exact ⟨_, List.mem_singleton_self _, σ, hσ, fun v _ => rfl⟩
    · rw [runS_split hB] at h
      obtain ⟨p, hp, τ0, hτ0, e⟩ := sig_cover _ _ (hσ v)
      obtain ⟨Ls', h', hin⟩ := splitAll_all h p hp
      have hwf := sig_wf _ p hp
      let k := Γ.length
      let σ' : Nat → Tree := fun w => if w < k then σ w else τ0 (w - k)
      have hσ' : HTyped (Γ ++ p.tys) σ' := by
        intro w
        by_cases hw : w < k
        · simp only [σ', hw, ↓reduceIte, tyAt_append_lt Γ p.tys w hw]; exact hσ w
        · have : w = k + (w - k) := by omega
          simp only [σ', hw, ↓reduceIte]
          rw [this, tyAt_append_add]
          simp only [k, Nat.add_sub_cancel_left]
          exact hτ0 _
      have hq : Scoped (Γ ++ p.tys).length (shift k p.shape) := by
        rw [List.length_append]; exact scoped_shift hwf k
      have hle : k ≤ (Γ ++ p.tys).length := by simp [k]
      obtain ⟨L', hL', τ, hτ, hag⟩ := ih _ _ _ _ h'
        (scoped_subst1 (scoped_mono ha hle) hq) (scoped_subst1 (scoped_mono hb hle) hq) σ' hσ'
      refine ⟨_, hin L' hL', τ, hτ, fun w hw => ?_⟩
      show σ w = fill τ (substL L'.steps (subst1 v (shift k p.shape) (.hole w)))
      simp only [subst1, HTree.bind]
      by_cases e' : w = v
      · subst e'
        simp only [↓reduceIte]
        rw [fill_substL, ← fill_congr (σ := σ') fun u hu => hag u (hq u hu), shift, fill_bind, e]
        apply fill_congr
        intro i _
        have hi : ¬ (Γ.length + i < Γ.length) := by omega
        simp [fill, σ', k, hi]
      · simp only [e', ↓reduceIte]
        have := hag w (Nat.lt_of_lt_of_le hw hle)
        rw [show σ' w = σ w by simp [σ', k, hw]] at this
        exact this
    · simp [runS, hB] at h

/-- **Uniqueness.** No two leaves have refined inputs that fill to the same
pair of trees, whatever fills their holes, typed or not. -/
theorem runS_unique : ∀ (n : Nat) (Γ : List HTy) (a b : HTree Nat) (Ls : List SLeaf),
    runS n Γ a b = some Ls → ∀ L1 ∈ Ls, ∀ L2 ∈ Ls, ∀ τ1 τ2 : Nat → Tree,
      fill τ1 (substL L1.steps a) = fill τ2 (substL L2.steps a) →
      fill τ1 (substL L1.steps b) = fill τ2 (substL L2.steps b) → L1 = L2 := by
  intro n
  induction n with
  | zero => intro Γ a b Ls h; simp [runS] at h
  | succ n ih =>
    intro Γ a b Ls h L1 hL1 L2 hL2 τ1 τ2 ea eb
    rcases hB : runB (n + 1) a b with ⟨r, k⟩ | v | _
    · simp only [runS, hB, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hL1 hL2
      rw [hL1, hL2]
    · rw [runS_split hB] at h
      obtain ⟨p1, hp1, Ls1, h1, L1', hL1', rfl⟩ := splitAll_mem h L1 hL1
      obtain ⟨p2, hp2, Ls2, h2, L2', hL2', rfl⟩ := splitAll_mem h L2 hL2
      let α1 : Nat → Tree := fun u => fill τ1 (substL L1'.steps (.hole u))
      let α2 : Nat → Tree := fun u => fill τ2 (substL L2'.steps (.hole u))
      have key : ∀ t : HTree Nat, v ∈ holes t →
          fill τ1 (substL (L1'.pre (v, shift Γ.length p1.shape)).steps t) =
            fill τ2 (substL (L2'.pre (v, shift Γ.length p2.shape)).steps t) → p1 = p2 := by
        intro t hv e
        simp only [SLeaf.pre, substL] at e
        rw [fill_substL τ1, fill_substL τ2] at e
        simp only [subst1, fill_bind] at e
        have e' := fill_eq_at e hv
        simp only [↓reduceIte, shift, fill_bind] at e'
        exact sig_disjoint _ hp1 hp2 e'
      have ep : p1 = p2 := by
        rcases runB_stuck _ _ _ _ hB with hv | hv
        · exact key a hv ea
        · exact key b hv eb
      subst ep
      rw [h1] at h2
      cases h2
      rw [ih _ _ _ _ h1 L1' hL1' L2' hL2' τ1 τ2 ea eb]
    · simp [runS, hB] at h

/-- Uniqueness, for instances: a typed filling is an instance of at most one leaf. -/
theorem runS_unique_inst {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) (ha : Scoped Γ.length a) (hb : Scoped Γ.length b)
    {σ : Nat → Tree} {L1 L2 : SLeaf} (hL1 : L1 ∈ Ls) (hL2 : L2 ∈ Ls) {τ1 τ2 : Nat → Tree}
    (h1 : L1.Inst Γ.length σ τ1) (h2 : L2.Inst Γ.length σ τ2) : L1 = L2 :=
  runS_unique n Γ a b Ls h L1 hL1 L2 hL2 τ1 τ2
    ((h1.fill_eq ha).symm.trans (h2.fill_eq ha)) ((h1.fill_eq hb).symm.trans (h2.fill_eq hb))

/-- **Every typed filling runs as the leaf it selects.** For every filling of
the holes that respects their types, exactly one leaf has it as an instance,
and disp's evaluator runs on the filled inputs to that leaf's result, filled,
at exactly that leaf's count. -/
theorem runS_complete_fill {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) (ha : Scoped Γ.length a) (hb : Scoped Γ.length b)
    {σ : Nat → Tree} (hσ : HTyped Γ σ) :
    ∃ L ∈ Ls, ∃ τ, L.Inst Γ.length σ τ ∧
      EvalDisp (fill σ a) (fill σ b) (fill τ L.res) L.cost ∧
      ∀ L' ∈ Ls, ∀ τ', L'.Inst Γ.length σ τ' → L' = L := by
  obtain ⟨L, hL, τ, hτ⟩ := runS_cover n Γ a b Ls h ha hb σ hσ
  refine ⟨L, hL, τ, hτ, ?_, fun L' hL' τ' h' => runS_unique_inst h ha hb hL' hL h' hτ⟩
  rw [hτ.fill_eq ha, hτ.fill_eq hb]
  exact runS_fill h hL τ

/-! ## Checking a type branch by branch -/

/-- A result that is a natural however its holes are filled by their types:
`zero`, `succ` of such a result, or a hole of type `nat`. -/
def natPat (Γ : List HTy) : HTree Nat → Bool
  | .leaf => true
  | .fork .leaf t => natPat Γ t
  | .hole v => tyAt Γ v == .nat
  | _ => false

/-- A natural pattern, its holes filled by their types, is a natural. -/
theorem natPat_fill {Γ : List HTy} {τ : Nat → Tree} (hτ : HTyped Γ τ) :
    ∀ {t : HTree Nat}, natPat Γ t = true → IsNat (fill τ t)
  | .leaf, _ => .zero
  | .fork .leaf t, h => .succ (natPat_fill hτ (t := t) h)
  | .hole v, h => by
    have := hτ v
    simp only [natPat, beq_iff_eq] at h
    rw [h] at this
    exact this
  | .stem _, h | .fork (.stem _) _, h | .fork (.fork _ _) _, h | .fork (.hole _) _, h => by
    simp [natPat] at h

/-- **Checking a type by splitting.** If every leaf's result is a natural
pattern, then on every filling of the holes by their types disp's evaluator
answers, with a natural. -/
theorem split_check_sound {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) (hc : ∀ L ∈ Ls, natPat L.ctx L.res = true)
    (ha : Scoped Γ.length a) (hb : Scoped Γ.length b) {σ : Nat → Tree} (hσ : HTyped Γ σ) :
    ∃ r m, EvalDisp (fill σ a) (fill σ b) r m ∧ IsNat r := by
  obtain ⟨L, hL, τ, hτ, hrun, _⟩ := runS_complete_fill h ha hb hσ
  exact ⟨_, _, hrun, natPat_fill hτ.1 (hc L hL)⟩

/-- And if every leaf's result is the same closed tree, that is the answer on
every typed filling. -/
theorem split_const_sound {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) {c : Tree} (hc : ∀ L ∈ Ls, L.res = ofTree c)
    (ha : Scoped Γ.length a) (hb : Scoped Γ.length b) {σ : Nat → Tree} (hσ : HTyped Γ σ) :
    ∃ m, EvalDisp (fill σ a) (fill σ b) c m := by
  obtain ⟨L, hL, τ, _, hrun, _⟩ := runS_complete_fill h ha hb hσ
  rw [hc L hL, fill_ofTree] at hrun
  exact ⟨_, hrun⟩

/-- Check `f : Nat → Nat` by applying it to a hole of type `nat` and splitting. -/
def checkNat (fuel : Nat) (f : Tree) : Bool :=
  match runS fuel [.nat] (ofTree f) (.hole 0) with
  | some Ls => Ls.all fun L => natPat L.ctx L.res
  | none => false

/-- The filling of every hole by one natural respects the context `[nat]`. -/
theorem htyped_const {n : Tree} (hn : IsNat n) : HTyped [.nat] fun _ => n
  | 0 => hn
  | _ + 1 => trivial

theorem scoped_ofTree (k : Nat) (t : Tree) : Scoped k (ofTree t) := by
  intro v hv; rw [holes_ofTree] at hv; cases hv

theorem scoped_hole0 : Scoped 1 (.hole 0) := by
  intro v hv; simp [holes] at hv; omega

/-- **What `checkNat` accepts is a function from naturals to naturals.** -/
theorem checkNat_sound {fuel : Nat} {f : Tree} (h : checkNat fuel f = true) :
    ∀ n, IsNat n → ∃ r m, EvalDisp f n r m ∧ IsNat r := by
  intro n hn
  unfold checkNat at h
  split at h
  · rename_i Ls hrun
    have := split_check_sound hrun (fun L hL => List.all_eq_true.mp h L hL)
      (scoped_ofTree _ f) scoped_hole0 (htyped_const hn)
    simpa [fill_ofTree, fill] using this
  · cases h

/-! ## Examples: the function that broke disp's checker, and one that refusing loses -/

/-- `1 = △ △ △`, and `2 = △ △ (△ △ △)` as data. -/
def oneD : Tree := .fork .leaf .leaf
def twoD : Tree := .fork .leaf oneD

/-- `λh. △ h (△ (△ △ (△ △ △))) (△ △ △)`, compiled: disp's `bad`. Compiled here by `Expr.lam`; disp's own compiler eta-reduces and builds a
smaller tree with the same answers at lower counts (`SymM.disp_compiled_examples`). -/
def badT : Tree :=
  Expr.lam ρ0 (.app (.app (.app (.const .leaf) (.var none)) (.const (.stem twoD))) (.const oneD))

/-- `λh. △ h (△ △ (△ △ △)) (△ △ △)`, compiled: disp's `f`, which its walker
accepted with a proof of `f n = zero` for every `n`. Compiled here by `Expr.lam`; disp's own compiler eta-reduces and builds a
smaller tree with the same answers at lower counts (`SymM.disp_compiled_examples`). -/
def twoT : Tree :=
  Expr.lam ρ0 (.app (.app (.app (.const .leaf) (.var none)) (.const twoD)) (.const oneD))

/-- `λh. △ h △ △`, compiled: disp's `{h} => t h zero t`. -/
def zeroT : Tree :=
  Expr.lam ρ0 (.app (.app (.app (.const .leaf) (.var none)) (.const .leaf)) (.const .leaf))

/-- **`bad`, split.** The sealed run refuses; the splitting walker splits the
hypothesis at the K-discard test on `△ h (△ (△ △ (△ △ △)))` into `zero`, where
the answer is the stem `△ (△ △ (△ △ △))`, and `succ n'`, where it is `zero`. -/
theorem badT_split :
    runH 20 (ofTree badT : HTree Nat) (.hole 0) = none ∧
    runS 10 [.nat] (ofTree badT) (.hole 0) = some
      [⟨[(0, .leaf)], [.nat], ofTree (.stem twoD), 4⟩,
       ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], .leaf, 6⟩] := by
  constructor <;> decide

/-- The refusals are `EvalH`'s, at any fuel: neither `bad`, nor disp's `f`, nor
`λh. △ h △ △` has a sealed run on a hole. -/
theorem sealed_refuses :
    (∀ r k, ¬ EvalH (ofTree badT : HTree Nat) (.hole 0) r k) ∧
    (∀ r k, ¬ EvalH (ofTree twoT : HTree Nat) (.hole 0) r k) ∧
    (∀ r k, ¬ EvalH (ofTree zeroT : HTree Nat) (.hole 0) r k) :=
  ⟨runB_stuck_no_run 10 _ _ 0 (by decide), runB_stuck_no_run 10 _ _ 0 (by decide),
    runB_stuck_no_run 10 _ _ 0 (by decide)⟩

/-- The same, written directly as disp's walker meets it: `△ h y` applied to `x`. -/
theorem badHead_split :
    runS 10 [.nat] (.fork (.hole 0) (ofTree (.stem twoD))) (ofTree oneD) = some
      [⟨[(0, .leaf)], [.nat], ofTree (.stem twoD), 1⟩,
       ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], .leaf, 2⟩] := by
  decide

/-- **So the check fails exactly on the `zero` branch**, and that branch is a
counterexample: `bad zero` is a stem, not a natural. -/
theorem badT_rejected :
    checkNat 10 badT = false ∧ EvalDisp badT .leaf (.stem twoD) 4 ∧ ¬ IsNat (.stem twoD) := by
  refine ⟨by decide, runDisp_sound 20 _ _ _ _ (by decide), fun h => by cases h⟩

/-- **disp's `f`, split.** It is a function from naturals to naturals, but not
the constant `zero`: the `zero` branch answers `2`. -/
theorem twoT_split :
    runS 10 [.nat] (ofTree twoT) (.hole 0) = some
      [⟨[(0, .leaf)], [.nat], ofTree twoD, 4⟩,
       ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], .leaf, 7⟩] ∧
    checkNat 10 twoT = true ∧ EvalDisp twoT .leaf twoD 4 := by
  refine ⟨by decide, by decide, runDisp_sound 20 _ _ _ _ (by decide)⟩

/-- **`λh. △ h △ △`, split.** The sealed run refuses it; the splitting walker
accepts it with two branches that both answer `zero`. -/
theorem zeroT_split :
    runH 20 (ofTree zeroT : HTree Nat) (.hole 0) = none ∧
    runS 10 [.nat] (ofTree zeroT) (.hole 0) = some
      [⟨[(0, .leaf)], [.nat], .leaf, 4⟩,
       ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], .leaf, 5⟩] ∧
    checkNat 10 zeroT = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- So `λh. △ h △ △` is `zero` on every natural. -/
theorem zeroT_zero : ∀ n, IsNat n → ∃ m, EvalDisp zeroT n .leaf m := by
  intro n hn
  have := split_const_sound (zeroT_split.2.1) (c := .leaf)
    (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> rfl)
    (scoped_ofTree _ _) scoped_hole0 (htyped_const hn)
  simpa [fill_ofTree, fill] using this

/-- **The split must follow the type.** Split by the raw signature of trees,
the same function keeps splitting stems and does not finish at this fuel, and
its fork branch answers the fresh hole `u` of `△ u w`, a tree, not `zero`:
`λh. △ h △ △` returns the left child of a fork. -/
theorem zeroT_treeSig :
    runS 30 [.tree] (ofTree zeroT) (.hole 0) = none ∧
    runS 10 [.tree, .tree, .tree] (ofTree zeroT)
        (subst1 0 (shift 1 (.fork (.hole 0) (.hole 1))) (.hole 0)) =
      some [⟨[], [.tree, .tree, .tree], .hole 1, 5⟩] ∧
    natPat [.tree, .tree, .tree] (.hole 1) = false ∧
    EvalDisp zeroT (.fork oneD .leaf) oneD 5 := by
  refine ⟨by decide, by decide, by decide, runDisp_sound 20 _ _ _ _ (by decide)⟩

/-! ## Parametricity after splitting -/

/-- **Parametricity within a leaf.** Fill a leaf's holes by `τ` and `τ'`,
related pointwise by `G`: disp's evaluator runs on both filled refined inputs,
at exactly the leaf's count, to results with the same skeleton, the leaf's
result. -/
theorem split_free_theorem {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) {L : SLeaf} (hL : L ∈ Ls) (G : Tree → Tree → Prop)
    {τ τ' : Nat → Tree} (hG : ∀ x, G (τ x) (τ' x)) :
    EvalDisp (fill τ (substL L.steps a)) (fill τ (substL L.steps b)) (fill τ L.res) L.cost ∧
    EvalDisp (fill τ' (substL L.steps a)) (fill τ' (substL L.steps b)) (fill τ' L.res) L.cost ∧
    Skel (V := Nat) G (fill τ L.res) (fill τ' L.res) :=
  ⟨runS_fill h hL τ, runS_fill h hL τ', L.res, τ, τ', hG, rfl, rfl⟩

/-- The same for the fillings of the original holes: two typed fillings that
are instances of one leaf, by fillings related pointwise by `G`, run at that
leaf's count to results of the same skeleton. -/
theorem split_free_inst {n : Nat} {Γ : List HTy} {a b : HTree Nat} {Ls : List SLeaf}
    (h : runS n Γ a b = some Ls) (ha : Scoped Γ.length a) (hb : Scoped Γ.length b)
    {L : SLeaf} (hL : L ∈ Ls) (G : Tree → Tree → Prop) {σ σ' τ τ' : Nat → Tree}
    (hσ : L.Inst Γ.length σ τ) (hσ' : L.Inst Γ.length σ' τ') (hG : ∀ x, G (τ x) (τ' x)) :
    EvalDisp (fill σ a) (fill σ b) (fill τ L.res) L.cost ∧
    EvalDisp (fill σ' a) (fill σ' b) (fill τ' L.res) L.cost ∧
    Skel (V := Nat) G (fill τ L.res) (fill τ' L.res) := by
  rw [hσ.fill_eq ha, hσ.fill_eq hb, hσ'.fill_eq ha, hσ'.fill_eq hb]
  exact split_free_theorem h hL G hG

/-- A relation respects the split at depth one: related naturals are both
`zero` or both successors. Pairs that are not both naturals are unconstrained. -/
def RespectsSplit (G : Tree → Tree → Prop) : Prop :=
  ∀ n n', IsNat n → IsNat n' → G n n' → (n = .leaf ↔ n' = .leaf)

/-- What a depth-one leaf fills its holes with, for related naturals: the
naturals themselves, or their predecessors. -/
def succRel (G : Tree → Tree → Prop) (m m' : Tree) : Prop := G m m' ∨ G (.fork .leaf m) (.fork .leaf m')

/-- **Related naturals take the same branch**, if the relation respects the split. -/
theorem respects_same_branch {G : Tree → Tree → Prop} (hG : RespectsSplit G) {n n' : Tree}
    (hn : IsNat n) (hn' : IsNat n') (hr : G n n') :
    (n = .leaf ∧ n' = .leaf) ∨
      ∃ m m', IsNat m ∧ IsNat m' ∧ n = .fork .leaf m ∧ n' = .fork .leaf m' := by
  cases hn with
  | zero => exact .inl ⟨rfl, (hG _ _ .zero hn' hr).mp rfl⟩
  | succ hm =>
    cases hn' with
    | zero => exact absurd ((hG _ _ (.succ hm) .zero hr).mpr rfl) (by intro h; cases h)
    | succ hm' => exact .inr ⟨_, _, hm, hm', rfl, rfl⟩

/-- **Parametricity after a depth-one split.** Let the splitting walker answer
a run on one hole of type `nat` with the two depth-one branches. For a relation
`G` that respects the split, related naturals select the same branch, and disp's
evaluator answers both at exactly that branch's count: each natural is an
instance of the branch, and the two results are the branch's result filled by
the two instances, which are `succRel G`-related.

Unlike `sealed_free_theorem`, which holds for every relation, this needs the
relation to respect the split (`split_agree_needed`). -/
theorem split_free_depth_one {fuel : Nat} {a b r0 r1 : HTree Nat} {c0 c1 : Nat}
    (ha : Scoped 1 a) (hb : Scoped 1 b)
    (h : runS fuel [.nat] a b = some
      [⟨[(0, .leaf)], [.nat], r0, c0⟩, ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], r1, c1⟩])
    {G : Tree → Tree → Prop} (hG : RespectsSplit G) {n n' : Tree}
    (hn : IsNat n) (hn' : IsNat n') (hr : G n n') :
    ∃ L ∈ [(⟨[(0, .leaf)], [.nat], r0, c0⟩ : SLeaf), ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], r1, c1⟩],
      ∃ τ τ', L.Inst 1 (fun _ => n) τ ∧ L.Inst 1 (fun _ => n') τ' ∧
        EvalDisp (fill (fun _ => n) a) (fill (fun _ => n) b) (fill τ L.res) L.cost ∧
        EvalDisp (fill (fun _ => n') a) (fill (fun _ => n') b) (fill τ' L.res) L.cost ∧
        Skel (V := Nat) (succRel G) (fill τ L.res) (fill τ' L.res) := by
  rcases respects_same_branch hG hn hn' hr with ⟨rfl, rfl⟩ | ⟨m, m', hm, hm', rfl, rfl⟩
  · have hi : (⟨[(0, .leaf)], [.nat], r0, c0⟩ : SLeaf).Inst 1 (fun _ => .leaf) (fun _ => .leaf) :=
      ⟨htyped_const .zero, fun v hv => by
        obtain rfl : v = 0 := by omega
        rfl⟩
    have := split_free_inst h ha hb (List.mem_cons_self ..) (succRel G) hi hi (fun _ => .inl hr)
    exact ⟨_, List.mem_cons_self .., _, _, hi, hi, this⟩
  · have hi : ∀ t, IsNat t →
        (⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], r1, c1⟩ : SLeaf).Inst 1
          (fun _ => .fork .leaf t) (fun _ => t) :=
      fun t ht => ⟨fun v => by match v with | 0 => exact ht | 1 => exact ht | _ + 2 => trivial,
        fun v hv => by
          obtain rfl : v = 0 := by omega
          rfl⟩
    have := split_free_inst h ha hb (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (succRel G)
      (hi m hm) (hi m' hm') (fun _ => .inr hr)
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), _, _, hi m hm, hi m' hm', this⟩

/-- A stem and `△` have the same skeleton only through a hole, so only if the
relation relates them. -/
theorem not_skel_stem_leaf {R : Tree → Tree → Prop} {u : Tree} (h : ¬ R (.stem u) .leaf) :
    ¬ Skel (V := Nat) R (.stem u) .leaf := by
  rintro ⟨t, σ, σ', hR, e, e'⟩
  cases t with
  | leaf => cases e
  | stem _ => cases e'
  | fork _ _ => cases e'
  | hole x =>
    simp only [fill] at e e'
    have := hR x
    rw [← e, ← e'] at this
    exact h this

/-- **The agreement condition cannot be dropped.** Relate `zero` to `succ zero`
by `G`: `G` does not respect the split, and `bad` splits in exactly two depth-one
branches. Its conclusion fails: `bad` answers `zero` and `succ zero` with
different counts, and with a stem and `△`, which have no common skeleton under
`succRel G`. -/
theorem split_agree_needed :
    let G : Tree → Tree → Prop := fun n n' => n = .leaf ∧ n' = oneD
    G .leaf oneD ∧ IsNat .leaf ∧ IsNat oneD ∧ ¬ RespectsSplit G ∧
    runS 10 [.nat] (ofTree badT) (.hole 0) = some
      [⟨[(0, .leaf)], [.nat], ofTree (.stem twoD), 4⟩,
       ⟨[(0, .fork .leaf (.hole 1))], [.nat, .nat], .leaf, 6⟩] ∧
    ¬ ∃ k r r', EvalDisp badT .leaf r k ∧ EvalDisp badT oneD r' k ∧
      Skel (V := Nat) (succRel G) r r' := by
  intro G
  refine ⟨⟨rfl, rfl⟩, .zero, .succ .zero, fun hG => ?_, badT_split.2, ?_⟩
  · have := (hG .leaf oneD .zero (.succ .zero) ⟨rfl, rfl⟩).mp rfl
    cases this
  · rintro ⟨k, r, r', h0, h1, hs⟩
    have e0 := h0.det (runDisp_sound 20 _ _ _ _ (by decide : runDisp 20 badT .leaf = some (.stem twoD, 4)))
    have e1 := h1.det (runDisp_sound 20 _ _ _ _ (by decide : runDisp 20 badT oneD = some (.leaf, 6)))
    obtain ⟨rfl, rfl⟩ := e0
    obtain ⟨rfl, _⟩ := e1
    refine not_skel_stem_leaf ?_ hs
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h

/-! ## Reading a hypothesis's encoding at the head is unsound, whatever the encoding -/

/-- With a stem `△ c` at the head and `△` as the argument, the branch `y`
enters only as `y △`; `△` and `△ △ (△ △)` both give `△ △` there. -/
theorem stem_head_same {c r r' : Tree} {k k' : Nat}
    (h : EvalDisp (.fork (.stem c) .leaf) .leaf r k)
    (h' : EvalDisp (.fork (.stem c) (.fork .leaf (.stem .leaf))) .leaf r' k') : r = r' := by
  cases h with
  | sk h1 =>
    cases h' with
    | sk h1' => obtain ⟨e, _⟩ := h1.det h1'; cases e; rfl
    | s h1' hne _ _ => exact absurd (h1.det h1').1.symm (hne _)
  | s h1 hne h2 h3 =>
    cases h' with
    | sk h1' => exact absurd (h1.det h1').1 (hne _)
    | s h1' _ h2' h3' =>
      obtain ⟨rfl, _⟩ := h1.det h1'
      cases h2; cases h2'
      exact (h3.det h3').1

/-- **No encoding of a hypothesis is safe to read at the head.** Whatever tree
`e` encodes the hypothesis, there are `y`, `x` and a natural `n`, `zero` or
`succ zero`, such that disp's evaluator answers `△ n y x`, and `△ e y x` does not
end with the same answer (it answers differently or not at all). So a walker
that runs `△ e y x` on the encoding checks some natural at the wrong branch. -/
theorem head_reads_encoding (e : Tree) :
    ∃ y x n, (n = .leaf ∨ n = oneD) ∧ (∃ r k, EvalDisp (.fork n y) x r k) ∧
      ∀ r k r' k', EvalDisp (.fork e y) x r k → EvalDisp (.fork n y) x r' k' → r ≠ r' := by
  match e with
  | .leaf =>
    refine ⟨.stem .leaf, .leaf, oneD, .inr rfl, ⟨_, _, .tleaf _ _ _⟩, ?_⟩
    intro r k r' k' h h'
    obtain ⟨rfl, _⟩ := h.det (.k _ _)
    obtain ⟨rfl, _⟩ := h'.det (.tleaf _ _ _)
    intro e; cases e
  | .fork w v =>
    let y : Tree := match w with | .leaf => .stem .leaf | _ => .leaf
    have hy : y ≠ w := by
      cases w <;> simp [y]
    refine ⟨y, .leaf, .leaf, .inl rfl, ⟨_, _, .k _ _⟩, ?_⟩
    intro r k r' k' h h'
    obtain ⟨rfl, _⟩ := h.det (.tleaf _ _ _)
    obtain ⟨rfl, _⟩ := h'.det (.k _ _)
    exact fun e => hy e.symm
  | .stem c =>
    by_cases hc : ∃ k, EvalDisp (.fork (.stem c) .leaf) .leaf .leaf k
    · obtain ⟨k0, h0⟩ := hc
      refine ⟨.fork .leaf (.stem .leaf), .leaf, .leaf, .inl rfl, ⟨_, _, .k _ _⟩, ?_⟩
      intro r k r' k' h h'
      obtain ⟨rfl, _⟩ := h'.det (.k _ _)
      rw [← stem_head_same h0 h]
      intro e; cases e
    · refine ⟨.leaf, .leaf, .leaf, .inl rfl, ⟨_, _, .k _ _⟩, ?_⟩
      intro r k r' k' h h' e
      obtain ⟨rfl, _⟩ := h'.det (.k _ _)
      exact hc ⟨k, e ▸ h⟩

/-- **disp's bug, for every hypothesis encoded as a fork.** With
`y = △ (△ △ (△ △ △))` and `x = △ △ △`, `△ e y x` answers `zero` for every fork
`e`, exactly as `△ (succ n) y x` does, while `△ zero y x` answers `y`, which is
not a natural. A walker that runs the head on the encoding sees only naturals
and would accept `bad : Nat → Nat`. -/
theorem fork_encoding_unsound :
    (∀ w v, EvalDisp (.fork (.fork w v) (.stem twoD)) oneD .leaf 2) ∧
    (∀ n, EvalDisp (.fork (.fork .leaf n) (.stem twoD)) oneD .leaf 2) ∧
    EvalDisp (.fork .leaf (.stem twoD)) oneD (.stem twoD) 1 ∧ ¬ IsNat (.stem twoD) :=
  ⟨fun _ _ => .tfork (.stem _ _) (.tleaf _ _ _), fun _ => .tfork (.stem _ _) (.tleaf _ _ _),
    .k _ _, fun h => by cases h⟩

end Tree
end TreeCalculus

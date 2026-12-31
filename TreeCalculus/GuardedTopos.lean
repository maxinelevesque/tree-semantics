/-
# The guarded tripos with stagewise entailment: presheaves on ω over realizability

`Tree.GPred` (in `TreeCalculus.GuardedTripos`) orders step-indexed predicates
by `GEnt`: one tree turns realizers of `φ` into realizers of `ψ` at every
point and every index. This module studies the second order on the same
predicates, `GEntPt`, in which the realizer may depend on the index but not on
the point: entailment holds at each stage separately, each stage realized.
This is how subobjects of a presheaf on `ω` are ordered: in the functor
category `[ω^op, RT]`, a subobject of a constant presheaf is a family of
realizability predicates, one per stage, with restriction maps, and inclusion
of subobjects is stagewise.

With `GEntPt` the predicates on a set again form a tripos. Conjunction,
disjunction, reindexing and the two quantifiers are those of `GPred`, and at
each stage they are those of `Tree.Tripos` (`stage_conj`, …), so their laws
hold stage by stage; the laws that need no new realizer (`⊤`, `⊥`,
projections, injections) come from `GPred` through `GEnt.toPt`, and
Beck–Chevalley is a statement about the predicates themselves
(`GPred.ex_beck_chevalley`, `GPred.all_beck_chevalley`), so it holds for both
orders. Implication is not the Kripke implication `GPred.imp`,
whose realizer works at every smaller index at once: for the stagewise order
that is not right adjoint to conjunction (`imp_not_adj_pt`). The implication
here, `impPt`, is given the stage as a numeral and returns a realizer for that
stage; informally it is the finite meet `⋀_{m ≤ n} (φ_m ⇒ ψ_m)` of the
realizability tripos, written as a table. It is right adjoint to conjunction
(`impPt_adj`) and commutes with reindexing on the nose.
The generic predicate is that of `GPred`, on `SType`.

In this order the bare index shift is the later modality. It is monotone
(`shift_mono_pt`), satisfies `next`, `K` and the Löb rule
(`lob_pt`, `lob_rule_pt`) with `impPt`, and `GPred.shift_lob_pointwise` is
exactly the Löb rule with the uniform Kripke implication in this order
(`lob_shift_imp_pt`). The suspended later `GPred.later` is equivalent to the
bare shift in this order (`later_iff_shift_pt`); in the uniform order the
shift is strictly stronger (`GPred.later_not_shift`). Uniform entailment
implies stagewise entailment (`GEnt.toPt`) and not conversely
(`pt_not_uniform`, `pt_not_uniform_lob`).

The second half makes the comparison with presheaves concrete. `PPred X` is
an `ω^op`-indexed family of realizability predicates `RPred X` with a
restriction `P (n+1) ⊢ P n` realized at each stage, ordered by stagewise
`Tree.Ent` (`PEnt`): these are the subobjects of the constant presheaf on `X`
in `[ω^op, RT]`, described in terms of the realizability tripos. Every
`GPred` is one (`GPred.toP`), with the stagewise order exactly `GEntPt`
(`gentPt_iff_pent`), and every `PPred` is equivalent to one whose restrictions
are inclusions (`PPred.strict`, `PPred.strict_equiv`): a realizer of the
strict predicate at stage `n` is a table that returns, on the numeral `m ≤ n`,
a realizer of stage `m`. So the fibres of the stagewise tripos are, as
preorders, the fibres of `[ω^op, −]` applied to the realizability tripos, in
the sense of `PPred`. The strictification is not the identity (`numP_not_gpred`).

The uniform order has the matching description one level down. `UPred X` is a
realizability predicate on `X × ℕ` with an action of `m ≤ n` realized by one
tree for all `m ≤ n` at once, ordered by entailment over `X × ℕ` (`UEnt`):
described in the realizability tripos, these are the subobjects of the
constant presheaf `∇X` over the internal poset `∇ω` of RT, where the stage
carries no realizer. Every `GPred` is one with `GEnt` as the order
(`gent_iff_uent`, which is `GPred.gent_iff_flat`), and every `UPred` is
equivalent to a `GPred` (`UPred.strict_equiv`).

* `GPred.stage`, `GEntPt`, **`gentPt_iff`**, `GEnt.toPt`   the stagewise order, entailment stage by stage
* `tabE`, **`tabE_ev`**   a table of values indexed by numerals, read by triage
* `conj_intro_pt`, `disj_elim_pt`, `ex_adj_pt`, `all_adj_pt`   the tripos laws stage by stage
* `impPt`, **`impPt_adj`**, `reindex_impPt`, `imp_ent_impPt`   the implication of the stagewise order
* **`imp_not_adj_pt`**   the uniform Kripke implication is not right adjoint to `∧` stagewise
* **`shift_mono_pt`**, `next_pt`, `shift_K_pt`, **`lob_pt`**, `lob_rule_pt`, `lob_shift_imp_pt`,
  `not_shift_bot_pt`   the bare shift is the later modality, with Löb
* **`later_iff_shift_pt`**   `later φ ⊣⊢ shift φ` stagewise
* **`pt_not_uniform`**, `pt_not_uniform_lob`   stagewise entailment does not imply uniform entailment
* `ofR_entPt_iff`, `at0_adj_ofR_pt`   the realizability tripos still embeds, with evaluation at `0` left adjoint
* `PPred`, `PEnt`, `PPred.restr_le`, `GPred.toP`, **`gentPt_iff_pent`**   presheaves of predicates
* `PPred.strict`, **`PPred.strict_equiv`**   every presheaf of predicates is equivalent to a `GPred`
* `numP`, **`numP_not_gpred`**   a presheaf of predicates whose restrictions are not inclusions
* `UPred`, `UEnt`, `GPred.toU`, **`gent_iff_uent`**, **`UPred.strict_equiv`**   the same for the
                                    uniform order and the internal poset `∇ω`

Which topos each order presents. Nothing here constructs a topos; the
tripos-to-topos construction is not formalized, and no statement identifying
either topos is proved. What is proved is at the level of predicates, and the
descriptions of subobjects in the two presheaf toposes that `PPred` and
`UPred` encode are my reading of those toposes, not formalized. (1) For
`GEntPt`: the predicates on `X` are, up to equivalence of preorders, the
families of realizability predicates on `X` indexed by `ω^op` with restriction
realized at each stage, ordered stagewise; that is how subobjects of the
constant presheaf `∇X` in the external functor category `[ω^op, RT]` are
ordered. That the topos of this tripos is equivalent to `[ω^op, RT]` is not
proved; it would need in addition that every presheaf on `ω` of objects of RT
is a subquotient of a constant one, and I have not checked a reference for
it. (2) For `GEnt`: the predicates on `X` are, up to equivalence, the
subobjects of `∇X` in presheaves on the internal poset `∇ω` of RT, in the
same informal sense. The two orders on `GPred` differ (`pt_not_uniform`),
but I do not prove that the two triposes are inequivalent. That its topos is that internal presheaf topos is likewise
not proved. Nor is a right adjoint to the embedding of the realizability
tripos (a limit over the stages) constructed for the stagewise order.
-/
import TreeCalculus.GuardedTripos

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Tables indexed by numerals -/

/-- A table of values read by triage on numerals: `tabE f k` evaluates to a
tree that, applied to `num m` with `m ≤ k`, returns the value of `f m`. All
entries are evaluated when the table is built. -/
def tabE {V : Type} (f : Nat → Expr V) : Nat → Expr V
  | 0 => consE (consE (f 0) (.const leaf)) (.const leaf)
  | k + 1 => consE (consE (f 0) (tabE (fun m => f (m + 1)) k)) (.const leaf)

/-- **A table returns its entries.** If each entry `f m`, `m ≤ k`, evaluates
to a value satisfying `Q m`, then the table evaluates, and on `num m` it
returns such a value. -/
theorem tabE_ev {V : Type} {ρ : V → Tree} :
    ∀ (k : Nat) (f : Nat → Expr V) (Q : Nat → Tree → Prop),
    (∀ m, m ≤ k → ∃ v, Ev ρ (f m) v ∧ Q m v) →
    ∃ t, Ev ρ (tabE f k) t ∧ ∀ m, m ≤ k → ∃ v, Eval t (num m) v ∧ Q m v
  | 0, f, Q, h => by
    obtain ⟨v, hv, hQ⟩ := h 0 (Nat.le_refl 0)
    refine ⟨_, consE_ev (consE_ev hv (.const _)) (.const _), fun m hm => ?_⟩
    rw [Nat.le_zero.mp hm]
    exact ⟨v, Eval.tleaf _ _ _, hQ⟩
  | k + 1, f, Q, h => by
    obtain ⟨v, hv, hQ⟩ := h 0 (Nat.zero_le _)
    obtain ⟨t, ht, htQ⟩ := tabE_ev k (fun m => f (m + 1)) (fun m => Q (m + 1))
      (fun m hm => h (m + 1) (by omega))
    refine ⟨_, consE_ev (consE_ev hv ht) (.const _), fun m hm => ?_⟩
    cases m with
    | zero => exact ⟨v, Eval.tleaf _ _ _, hQ⟩
    | succ m =>
      obtain ⟨w, hw, hwQ⟩ := htQ m (by omega)
      exact ⟨w, Eval.tstem hw, hwQ⟩

/-! ## The stagewise order -/

namespace GPred
variable {X Y : Type}

/-- The realizability predicate of `φ` at stage `n`. -/
def stage (φ : GPred X) (n : Nat) : RPred X := fun x a => φ.P x n a

end GPred

/-- **Stagewise entailment.** At each index some tree turns realizers of `φ`
into realizers of `ψ`, uniformly in the point; the tree may depend on the
index. -/
def GEntPt {X : Type} (φ ψ : GPred X) : Prop :=
  ∀ n, ∃ e, ∀ x a, φ.P x n a → ∃ b, Eval e a b ∧ ψ.P x n b

/-- **Stagewise entailment is entailment of the realizability tripos at each
stage.** -/
theorem gentPt_iff {X : Type} (φ ψ : GPred X) :
    GEntPt φ ψ ↔ ∀ n, Ent (φ.stage n) (ψ.stage n) := Iff.rfl

theorem GEntPt.refl {X : Type} (φ : GPred X) : GEntPt φ φ :=
  fun n => Ent.refl (φ.stage n)

theorem GEntPt.trans {X : Type} {φ ψ χ : GPred X} (h1 : GEntPt φ ψ) (h2 : GEntPt ψ χ) :
    GEntPt φ χ :=
  fun n => Ent.trans (h1 n) (h2 n)

/-- Uniform entailment implies stagewise entailment. -/
theorem GEnt.toPt {X : Type} {φ ψ : GPred X} (h : GEnt φ ψ) : GEntPt φ ψ := by
  obtain ⟨e, he⟩ := h
  exact fun n => ⟨e, fun x a ha => he x n a ha⟩

namespace GPred
variable {X Y : Type}

/-! ## The tripos laws, stage by stage -/

theorem stage_top (n : Nat) : (top : GPred X).stage n = rtop := rfl
theorem stage_bot (n : Nat) : (bot : GPred X).stage n = rbot := rfl
theorem stage_conj (φ ψ : GPred X) (n : Nat) :
    (conj φ ψ).stage n = rand (φ.stage n) (ψ.stage n) := rfl
theorem stage_disj (φ ψ : GPred X) (n : Nat) :
    (disj φ ψ).stage n = ror (φ.stage n) (ψ.stage n) := rfl
theorem stage_reindex (f : X → Y) (ψ : GPred Y) (n : Nat) :
    (reindex f ψ).stage n = Tree.reindex f (ψ.stage n) := rfl
theorem stage_ex (f : X → Y) (φ : GPred X) (n : Nat) :
    (ex f φ).stage n = rex f (φ.stage n) := rfl
theorem stage_all (f : X → Y) (φ : GPred X) (n : Nat) :
    (all f φ).stage n = rall f (φ.stage n) := rfl

theorem conj_intro_pt {χ φ ψ : GPred X} (h1 : GEntPt χ φ) (h2 : GEntPt χ ψ) :
    GEntPt χ (conj φ ψ) :=
  fun n => and_intro (h1 n) (h2 n)

theorem disj_elim_pt {φ ψ χ : GPred X} (h1 : GEntPt φ χ) (h2 : GEntPt ψ χ) :
    GEntPt (disj φ ψ) χ :=
  fun n => or_elim (h1 n) (h2 n)

theorem reindex_mono_pt (f : X → Y) {ψ ψ' : GPred Y} (h : GEntPt ψ ψ') :
    GEntPt (reindex f ψ) (reindex f ψ') :=
  fun n => Tree.reindex_mono f (h n)

/-- `∃_f ⊣ f^*` for the stagewise order. -/
theorem ex_adj_pt (f : X → Y) (φ : GPred X) (ψ : GPred Y) :
    GEntPt (ex f φ) ψ ↔ GEntPt φ (reindex f ψ) :=
  ⟨fun h n => (Tree.ex_adj f (φ.stage n) (ψ.stage n)).mp (h n),
   fun h n => (Tree.ex_adj f (φ.stage n) (ψ.stage n)).mpr (h n)⟩

/-- `f^* ⊣ ∀_f` for the stagewise order. -/
theorem all_adj_pt (f : X → Y) (φ : GPred X) (ψ : GPred Y) :
    GEntPt (reindex f ψ) φ ↔ GEntPt ψ (all f φ) :=
  ⟨fun h n => (Tree.all_adj f (φ.stage n) (ψ.stage n)).mp (h n),
   fun h n => (Tree.all_adj f (φ.stage n) (ψ.stage n)).mpr (h n)⟩

/-! ## Implication for the stagewise order -/

/-- **Stagewise Kripke implication.** At index `n`, a tree that, given the
numeral of any `m ≤ n`, returns a realizer of `φ ⇒ ψ` at stage `m`. -/
def impPt (φ ψ : GPred X) : GPred X :=
  ⟨fun x n e => ∀ m, m ≤ n → ∃ f, Eval e (num m) f ∧
      ∀ a, φ.P x m a → ∃ b, Eval f a b ∧ ψ.P x m b,
   fun h m hm => h m (by omega)⟩

theorem reindex_impPt (f : X → Y) (φ ψ : GPred Y) :
    reindex f (impPt φ ψ) = impPt (reindex f φ) (reindex f ψ) := rfl

/-- The uniform Kripke implication entails the stagewise one, uniformly. -/
theorem imp_ent_impPt (φ ψ : GPred X) : GEnt (imp φ ψ) (impPt φ ψ) :=
  ⟨stem leaf, fun _ _ e he => ⟨fork leaf e, Eval.stem _ _, fun m hm =>
    ⟨e, Eval.k _ _, he m hm⟩⟩⟩

/-- **Implication is right adjoint to conjunction**, for the stagewise order.
From left to right the realizer at stage `n` builds, from a realizer `c` of
`χ`, the table of the curried realizers of the stages `m ≤ n`. -/
theorem impPt_adj (χ φ ψ : GPred X) : GEntPt (conj χ φ) ψ ↔ GEntPt χ (impPt φ ψ) := by
  constructor
  · intro h n
    let d : Nat → Tree := fun m => Classical.choose (h m)
    have hd : ∀ m x a, (conj χ φ).P x m a → ∃ b, Eval (d m) a b ∧ ψ.P x m b :=
      fun m => Classical.choose_spec (h m)
    refine ⟨lam ρ0 (tabE (fun m => .app (.const (curryT (d m))) (.var none)) n),
      fun x c hc => ?_⟩
    obtain ⟨t, ht, htQ⟩ := tabE_ev (ρ := ext ρ0 c) n
      (fun m => .app (.const (curryT (d m))) (.var none))
      (fun m f => ∀ a, φ.P x m a → ∃ b, Eval f a b ∧ ψ.P x m b)
      (fun m hm => ⟨curryAt (d m) c, Ev.app (.const _) (Ev.var none) (curry_eval _ _),
        fun a ha => by
          obtain ⟨b, hb, hψ⟩ := hd m x (fork c a) ⟨c, a, rfl, χ.mono_le hm hc, ha⟩
          exact ⟨b, (curry_beta _ _ _ _).mpr hb, hψ⟩⟩)
    exact ⟨t, lam_spec ht, htQ⟩
  · intro h n
    obtain ⟨g, hg⟩ := h n
    refine ⟨lam ρ0 (.app (.app (.app (.const g) (.app (.const fstT) (.var none)))
      (.const (num n))) (.app (.const sndT) (.var none))), ?_⟩
    rintro x p ⟨c, a, rfl, hc, ha⟩
    obtain ⟨e, he, himp⟩ := hg x c hc
    obtain ⟨f, hf, hfa⟩ := himp n (Nat.le_refl n)
    obtain ⟨b, hb, hψ⟩ := hfa a ha
    exact ⟨b, lam_spec (Ev.app
      (Ev.app (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) he)
        (.const _) hf)
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hb), hψ⟩

/-- The bare shift is monotone for the stagewise order: at stage `n + 1` the
realizer of stage `n` serves, and at stage `0` the identity. -/
theorem shift_mono_pt {φ ψ : GPred X} (h : GEntPt φ ψ) : GEntPt (shift φ) (shift ψ) := by
  intro n
  cases n with
  | zero => exact ⟨idT, fun _ a _ => ⟨a, idT_eval a, fun m hm => absurd hm (Nat.not_lt_zero m)⟩⟩
  | succ k =>
    obtain ⟨e, he⟩ := h k
    refine ⟨e, fun x a ha => ?_⟩
    obtain ⟨b, hb, hψ⟩ := he x a (ha k (Nat.lt_succ_self k))
    exact ⟨b, hb, fun m hm => ψ.mono_le (by omega) hψ⟩

/-- **The uniform Kripke implication is not the implication of the stagewise
order.** `⊤ ∧ shift (thunk codePred) ⊢ shift codePred` holds stagewise, but
`⊤ ⊢ shift (thunk codePred) ⇒ shift codePred` with `GPred.imp` fails even
stagewise: at
index `1` its realizer would be one tree that terminates on every tree (index
`0`) and forces every suspension (index `1`), which `no_total_force` rules
out. -/
theorem imp_not_adj_pt :
    GEntPt (conj top (shift (thunk codePred))) (shift codePred)
      ∧ ¬ GEntPt top (imp (shift (thunk codePred)) (shift codePred)) := by
  refine ⟨(conj_right _ _).toPt.trans (shift_mono_pt (thunk_ent codePred).toPt), ?_⟩
  intro h
  obtain ⟨g, hg⟩ := h 1
  obtain ⟨e, he, himp⟩ := hg leaf leaf trivial
  apply no_total_force
  refine ⟨e, fun t => ?_, fun t w hw => ?_⟩
  · obtain ⟨b, hb, _⟩ := himp 0 (Nat.zero_le 1) t (fun m hm => absurd hm (Nat.not_lt_zero m))
    exact ⟨b, hb⟩
  · obtain ⟨e', he', himp'⟩ := hg w leaf trivial
    cases he.det he'
    obtain ⟨b, hb, hP⟩ := himp' 1 (Nat.le_refl 1) t (fun _ _ => ⟨w, hw, rfl⟩)
    have hbw : b = w := hP 0 Nat.zero_lt_one
    subst hbw
    exact hb

/-! ## The bare shift as the later modality -/

/-- **Next**: `φ ⊢ shift φ`, uniformly, realized by the identity. -/
theorem next_pt (φ : GPred X) : GEnt φ (shift φ) :=
  ⟨idT, fun _ _ a ha => ⟨a, idT_eval a, fun _ hm => φ.mono_le (Nat.le_of_lt hm) ha⟩⟩

/-- **K**: `shift (φ ⇒ ψ) ∧ shift φ ⊢ shift ψ`, for the stagewise implication. -/
theorem shift_K_pt (φ ψ : GPred X) :
    GEntPt (conj (shift (impPt φ ψ)) (shift φ)) (shift ψ) := by
  intro n
  cases n with
  | zero => exact ⟨idT, fun _ a _ => ⟨a, idT_eval a, fun m hm => absurd hm (Nat.not_lt_zero m)⟩⟩
  | succ k =>
    refine ⟨lam ρ0 (.app (.app (.app (.const fstT) (.var none)) (.const (num k)))
      (.app (.const sndT) (.var none))), ?_⟩
    rintro x p ⟨u, v, rfl, hu, hv⟩
    obtain ⟨f, hf, hfa⟩ := hu k (Nat.lt_succ_self k) k (Nat.le_refl k)
    obtain ⟨b, hb, hψ⟩ := hfa v (hv k (Nat.lt_succ_self k))
    exact ⟨b, lam_spec (Ev.app
      (Ev.app (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (.const _) hf)
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hb),
      fun m hm => ψ.mono_le (by omega) hψ⟩

/-- `e (num k) (… (e (num 0) △))`, under the binder `e`. -/
def iterPt : Nat → Expr (Option Empty)
  | 0 => .app (.app (.var none) (.const (num 0))) (.const leaf)
  | k + 1 => .app (.app (.var none) (.const (num (k + 1)))) (iterPt k)

/-- **The Löb rule for the bare shift**, stagewise: `(shift φ ⇒ φ) ⊢ φ` with
the stagewise implication, realized at stage `n` by
`λe. e n (e (n-1) (… (e 0 △)))`. -/
theorem lob_pt (φ : GPred X) : GEntPt (impPt (shift φ) φ) φ := by
  intro n
  refine ⟨lam ρ0 (iterPt n), fun x e he => ?_⟩
  have key : ∀ k, k ≤ n → ∃ b, Ev (ext ρ0 e) (iterPt k) b ∧ φ.P x k b := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨f, hf, hfa⟩ := he 0 hk
      obtain ⟨b, hb, h⟩ := hfa leaf (fun m hm => absurd hm (Nat.not_lt_zero m))
      exact ⟨b, Ev.app (Ev.app (Ev.var none) (.const _) hf) (.const _) hb, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha, hφ⟩ := ih (by omega)
      obtain ⟨f, hf, hfa⟩ := he (k + 1) hk
      obtain ⟨b, hb, h⟩ := hfa a (fun _ hm => φ.mono_le (by omega) hφ)
      exact ⟨b, Ev.app (Ev.app (Ev.var none) (.const _) hf) ha hb, h⟩
  obtain ⟨b, hb, h⟩ := key n (Nat.le_refl n)
  exact ⟨b, lam_spec hb, h⟩

/-- **The Löb rule**: if `χ ∧ shift φ ⊢ φ` stagewise then `χ ⊢ φ` stagewise. -/
theorem lob_rule_pt {χ φ : GPred X} (h : GEntPt (conj χ (shift φ)) φ) : GEntPt χ φ :=
  ((impPt_adj _ _ _).mp h).trans (lob_pt φ)

/-- `GPred.shift_lob_pointwise` is the Löb rule for the bare shift with the
uniform Kripke implication, in the stagewise order. -/
theorem lob_shift_imp_pt (φ : GPred X) : GEntPt (imp (shift φ) φ) φ :=
  shift_lob_pointwise φ

/-- `shift ⊥ ⊢ ⊥` fails stagewise, at stage `0`. -/
theorem not_shift_bot_pt : ¬ GEntPt (shift (bot : GPred Unit)) bot := by
  intro h
  obtain ⟨e, he⟩ := h 0
  obtain ⟨_, _, hb⟩ := he () leaf (fun m hm => absurd hm (Nat.not_lt_zero m))
  exact hb

/-- **The suspended later is the bare shift, stagewise.** `later φ ⊢ shift φ`
by forcing at stages `n + 1` and the identity at stage `0`, and
`shift φ ⊢ later φ` uniformly (`shift_later`). -/
theorem later_iff_shift_pt (φ : GPred X) :
    GEntPt (later φ) (shift φ) ∧ GEntPt (shift φ) (later φ) := by
  refine ⟨fun n => ?_, (shift_later φ).toPt⟩
  cases n with
  | zero => exact ⟨idT, fun _ a _ => ⟨a, idT_eval a, fun m hm => absurd hm (Nat.not_lt_zero m)⟩⟩
  | succ k =>
    refine ⟨forceT, fun x t ht => ?_⟩
    obtain ⟨b, hb, hφ⟩ := ht k (Nat.lt_succ_self k)
    exact ⟨b, lam_spec (Ev.app (Ev.var none) (.const _) hb),
      fun m hm => φ.mono_le (by omega) hφ⟩

/-! ## Comparing the two orders -/

/-- **Stagewise entailment does not imply uniform entailment.** -/
theorem pt_not_uniform :
    GEntPt (shift (thunk codePred)) (shift codePred)
      ∧ ¬ GEnt (shift (thunk codePred)) (shift codePred) :=
  ⟨shift_mono_pt (thunk_ent codePred).toPt, shift_not_mono.2⟩

/-- The same separation through Löb: for `heightPred` the Löb rule of the bare
shift holds stagewise but not uniformly. -/
theorem pt_not_uniform_lob :
    GEntPt (imp (shift heightPred) heightPred) heightPred
      ∧ ¬ GEnt (imp (shift heightPred) heightPred) heightPred :=
  ⟨lob_shift_imp_pt heightPred, shift_lob_fails.2⟩

/-! ## The realizability tripos inside -/

/-- The constant predicates embed the realizability tripos in the stagewise
order too. -/
theorem ofR_entPt_iff (φ ψ : RPred X) : GEntPt (ofR φ) (ofR ψ) ↔ Ent φ ψ :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- **Evaluation at `0` is left adjoint to the embedding**, stagewise. -/
theorem at0_adj_ofR_pt (φ : GPred X) (ψ : RPred X) : Ent (at0 φ) ψ ↔ GEntPt φ (ofR ψ) := by
  constructor
  · rintro ⟨e, he⟩ n
    exact ⟨e, fun x a ha => he x a (φ.mono_le (Nat.zero_le n) ha)⟩
  · intro h
    exact h 0

end GPred

/-! ## Presheaves of realizability predicates on ω -/

/-- A presheaf of realizability predicates on `ω`: a predicate `P n` at each
stage and a restriction `P (n+1) ⊢ P n`, realized at each stage by a tree
that may depend on the stage. -/
structure PPred (X : Type) where
  P : Nat → RPred X
  restr : ∀ n, Ent (P (n + 1)) (P n)

/-- Stagewise entailment of presheaves of predicates. -/
def PEnt {X : Type} (Φ Ψ : PPred X) : Prop := ∀ n, Ent (Φ.P n) (Ψ.P n)

namespace PPred
variable {X : Type}

/-- Restriction along `m ≤ n`. -/
theorem restr_le (Φ : PPred X) {m n : Nat} (h : m ≤ n) : Ent (Φ.P n) (Φ.P m) := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact Ent.refl _
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact (Φ.restr n).trans (ih (by omega))
    · rw [Nat.le_antisymm h hge]; exact Ent.refl _

/-- **The strictification.** At stage `n`, a tree that returns, on the numeral
of each `m ≤ n`, a realizer of `Φ` at stage `m`. Its restrictions are
inclusions. -/
def strict (Φ : PPred X) : GPred X :=
  ⟨fun x n t => ∀ m, m ≤ n → ∃ b, Eval t (num m) b ∧ Φ.P m x b,
   fun h m hm => h m (by omega)⟩

end PPred

/-- A `GPred` as a presheaf of predicates, with the identity as restriction. -/
def GPred.toP {X : Type} (φ : GPred X) : PPred X :=
  ⟨φ.stage, fun _ => ⟨idT, fun _ a ha => ⟨a, idT_eval a, φ.mono ha⟩⟩⟩

/-- **The stagewise order is the order of presheaves of predicates.** -/
theorem gentPt_iff_pent {X : Type} (φ ψ : GPred X) : GEntPt φ ψ ↔ PEnt φ.toP ψ.toP := Iff.rfl

namespace PPred
variable {X : Type}

theorem strict_ent (Φ : PPred X) : PEnt Φ.strict.toP Φ := by
  intro n
  refine ⟨lam ρ0 (.app (.var none) (.const (num n))), fun x t ht => ?_⟩
  obtain ⟨b, hb, hΦ⟩ := ht n (Nat.le_refl n)
  exact ⟨b, lam_spec (Ev.app (Ev.var none) (.const _) hb), hΦ⟩

theorem ent_strict (Φ : PPred X) : PEnt Φ Φ.strict.toP := by
  intro n
  have hc : ∀ m, ∃ e, m ≤ n → ∀ x a, Φ.P n x a → ∃ b, Eval e a b ∧ Φ.P m x b := by
    intro m
    by_cases hm : m ≤ n
    · obtain ⟨e, he⟩ := Φ.restr_le hm
      exact ⟨e, fun _ => he⟩
    · exact ⟨leaf, fun h => absurd h hm⟩
  let r : Nat → Tree := fun m => Classical.choose (hc m)
  have hr : ∀ m, m ≤ n → ∀ x a, Φ.P n x a → ∃ b, Eval (r m) a b ∧ Φ.P m x b :=
    fun m => Classical.choose_spec (hc m)
  refine ⟨lam ρ0 (tabE (fun m => .app (.const (r m)) (.var none)) n), fun x a ha => ?_⟩
  obtain ⟨t, ht, htQ⟩ := tabE_ev (ρ := ext ρ0 a) n
    (fun m => .app (.const (r m)) (.var none)) (fun m b => Φ.P m x b)
    (fun m hm => by
      obtain ⟨b, hb, hΦ⟩ := hr m hm x a ha
      exact ⟨b, Ev.app (.const _) (Ev.var none) hb, hΦ⟩)
  exact ⟨t, lam_spec ht, htQ⟩

/-- **Every presheaf of predicates is equivalent to a `GPred`**, stagewise:
`GPred.toP` is essentially surjective for `PEnt`, and by `gentPt_iff_pent`
it is full and faithful, so it is an equivalence of preorders. -/
theorem strict_equiv (Φ : PPred X) : PEnt Φ Φ.strict.toP ∧ PEnt Φ.strict.toP Φ :=
  ⟨Φ.ent_strict, Φ.strict_ent⟩

end PPred

/-- The predecessor on numerals, by triage. -/
def predT : Tree := fork (fork leaf idT) leaf

theorem predT_eval (n : Nat) : Eval predT (num (n + 1)) (num n) :=
  Eval.tstem (idT_eval _)

/-- The presheaf of predicates on `Unit` realized at stage `n` by the numeral
`n` alone; restriction is the predecessor. -/
def numP : PPred Unit :=
  ⟨fun n _ a => a = num n, fun n => ⟨predT, by
    rintro _ a rfl
    exact ⟨num n, predT_eval n, rfl⟩⟩⟩

theorem num_succ_ne (n : Nat) : num (n + 1) ≠ num n := by
  induction n with
  | zero => intro h; cases h
  | succ n ih => intro h; exact ih (Tree.stem.inj h)

/-- **The strictification is needed.** `numP` is not literally the presheaf of
any `GPred`: its restrictions are not inclusions. It is equivalent to one
(`PPred.strict_equiv`). -/
theorem numP_not_gpred : ¬ ∃ φ : GPred Unit, ∀ n x a, φ.P x n a ↔ numP.P n x a := by
  rintro ⟨φ, hφ⟩
  have h1 : φ.P () 1 (num 1) := (hφ 1 () (num 1)).mpr rfl
  have h0 : numP.P 0 () (num 1) := (hφ 0 () (num 1)).mp (φ.mono h1)
  exact num_succ_ne 0 h0

/-! ## Uniform entailment: presheaves on the internal poset `∇ω` -/

/-- A subobject of the constant presheaf `∇X` over the internal poset `∇ω` of
the realizability topos, described in the realizability tripos: a predicate on
`X × ℕ` with an action of `m ≤ n` realized by one tree for all `m ≤ n`, the
same output serving every smaller stage (a universal quantifier over a `∇`
set is an intersection). -/
structure UPred (X : Type) where
  S : RPred (X × Nat)
  restr : ∃ ρ, ∀ x n m, m ≤ n → ∀ a, S (x, n) a → ∃ b, Eval ρ a b ∧ S (x, m) b

/-- Entailment of such predicates: entailment over `X × ℕ`. -/
def UEnt {X : Type} (Φ Ψ : UPred X) : Prop := Ent Φ.S Ψ.S

/-- A `GPred` as a `UPred`, with the identity as action. -/
def GPred.toU {X : Type} (φ : GPred X) : UPred X :=
  ⟨φ.flat, ⟨idT, fun _ _ _ hm a ha => ⟨a, idT_eval a, φ.mono_le hm ha⟩⟩⟩

/-- **The uniform order is the order of `UPred`.** -/
theorem gent_iff_uent {X : Type} (φ ψ : GPred X) : GEnt φ ψ ↔ UEnt φ.toU ψ.toU :=
  GPred.gent_iff_flat φ ψ

namespace UPred
variable {X : Type}

/-- The strictification: realizers of every smaller stage. -/
def strict (Φ : UPred X) : GPred X :=
  ⟨fun x n a => ∀ m, m ≤ n → Φ.S (x, m) a, fun h m hm => h m (by omega)⟩

/-- **Every `UPred` is equivalent to a `GPred`**, uniformly: the action
realizer turns a realizer at stage `n` into one realizer of every stage
`m ≤ n`, and the identity goes back. -/
theorem strict_equiv (Φ : UPred X) : UEnt Φ Φ.strict.toU ∧ UEnt Φ.strict.toU Φ := by
  refine ⟨?_, ⟨idT, fun p a ha => ⟨a, idT_eval a, ha p.2 (Nat.le_refl _)⟩⟩⟩
  obtain ⟨ρ, hρ⟩ := Φ.restr
  refine ⟨ρ, fun p a ha => ?_⟩
  obtain ⟨b, hb, _⟩ := hρ p.1 p.2 p.2 (Nat.le_refl _) a ha
  refine ⟨b, hb, fun m hm => ?_⟩
  obtain ⟨b', hb', hS⟩ := hρ p.1 p.2 m hm a ha
  cases hb.det hb'
  exact hS

end UPred

end Tree
end TreeCalculus

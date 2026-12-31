/-
# A guarded realizability tripos over trees

`Tree.Tripos` builds the realizability tripos over trees; `Tree.Guard` checks
the axioms of GL for the later modality on step-indexed predicates on trees,
as validity. This module puts the two together at the level of triposes. A
predicate on a set `X` is a family `X → Nat → Tree → Prop`, closed downwards
in the index (`GPred`), and one predicate entails another when a single tree
turns realizers of the first into realizers of the second at every point and
every index (`GEnt`). Implication is Kripke implication: it quantifies over
the smaller indices. Each fibre is a Heyting prealgebra, reindexing has both
adjoints, Beck–Chevalley holds, and there is a generic predicate, on the set
of step-indexed types `SType`.

The later modality has to be chosen with care, because realizers are run
eagerly and entailment is uniform in the index. The plain index shift
(`shift`), whose realizers at index `0` are all trees, is not monotone for
this entailment (`shift_not_mono`): a realizer of `shift φ ⊢ shift ψ` must
terminate on every tree, and no tree can force every thunk and still
terminate (`no_total_force`). Nor does the Löb rule hold for it with one
realizer for all indices (`shift_lob_fails`); it holds with a realizer that
depends on the index (`shift_lob_pointwise`). The later modality used here,
`later`, is the shift of `thunk φ`, whose realizers are trees that return a
realizer of `φ` when applied to a leaf. `thunk φ` is isomorphic to `φ` in the
fibre, but the shift does not respect that isomorphism (`later_not_shift`):
the suspension is what lets a realizer pass a realizer of `▷φ` on without
forcing it, which at index `0` might diverge. For `later` the Löb rule `(▷φ ⇒ φ) ⊢ φ` holds as
an entailment of the tripos, realized by one tree `lobT` built from the
fixed-point combinator `fixT` of `Tree.Guarded`.

For predicates whose realizers are functions and whose index is a budget of
steps, the plain shift suffices, and the realizer of Löb is `fixT` itself:
every unfolding of the fixed point costs a step, and that step pays for the
`▷`. This holds with the step count of `EvalC` (`lob_pi`) and with disp's
step count (`lob_piD`), so disp's count serves as the clock for the function
types of `SType.piD`. It does not serve as the clock for every predicate:
the index of `GPred` is abstract, and for predicates on data (`heightPred`)
the plain shift has no uniform Löb realizer at all.

The constant predicates embed the tripos of `Tree.Tripos`, preserving and
reflecting entailment and preserving the connectives (`ofR`); the embedding
has a right adjoint, the limit over the indices, and a left adjoint,
evaluation at index `0`.

* `GPred`, `GEnt`                   predicates closed downwards in the index, uniform entailment
* `GPred.conj`, `disj`, `imp`, `top`, `bot`   the fibrewise Heyting structure, implication Kripke
* `GPred.conj_intro`, `disj_elim`, **`GPred.imp_adj`**   meets, joins, implication
* `GPred.reindex`, `ex`, `all`, **`GPred.ex_adj`**, **`GPred.all_adj`**   `∃_f ⊣ f^* ⊣ ∀_f`
* `GPred.ex_beck_chevalley`, `GPred.all_beck_chevalley`   Beck–Chevalley
* `GPred.generic`, **`GPred.generic_spec`**   a generic predicate, on `SType`
* `GPred.thunk`, `GPred.shift`, `GPred.later`   suspension, index shift, and `▷ = shift ∘ thunk`
* `GPred.next`, `later_mono`, `later_conj`, `conj_later`, `later_K`, `later_four`
                                    the modal laws, each realized by one tree
* **`GPred.lob`**, `lob_spec`, `lob_valid`, `lob_rule`, `lob_GL`   the Löb rule, realized by `lobT`
* **`GPred.not_later_bot`**         `▷⊥ ⊢ ⊥` fails
* **`GPred.no_total_force`**, **`GPred.shift_not_mono`**   the plain shift is not monotone
* **`GPred.shift_lob_fails`**, `shift_lob_pointwise`   and has Löb only index by index
* `GPred.piPred`, **`GPred.lob_pi`**, `piDPred`, **`GPred.lob_piD`**   on function types the plain
                                    shift has Löb, realized by `fixT`, with `EvalC`'s count or
                                    disp's count as the clock
* `GPred.ofR`, **`GPred.ofR_ent_iff`**, `ofR_conj`, `ofR_imp`, `ofR_ex`, `ofR_all`, …
                                    the realizability tripos embeds as the constant predicates
* `GPred.ofR_adj_lim`, `GPred.at0_adj_ofR`   its adjoints: limit and evaluation at `0`

What is not proved. The construction of a topos from this tripos is the
standard tripos-to-topos construction and is not formalized; nor is it proved
that the topos obtained is equivalent to presheaves on the natural numbers
over the effective topos, or to any other topos in the literature. The order
used here, with one realizer for all indices, is the one asked for; with a
realizer allowed to depend on the index the plain shift would satisfy Löb
(`shift_lob_pointwise`), but that order is not developed. `later` is checked
against reindexing on the nose (`reindex_later`) but no internal fixed-point
theorem for guarded recursive predicates is proved here (`Tree.gfix` is the
version for predicates on trees). Realizers are run with `Eval`; disp's
evaluator enters only through `SType.piD`.
-/
import TreeCalculus.Disp

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Predicates indexed by stages -/

/-- A guarded realizability predicate on `X`: at each point and each index a
set of realizers, closed downwards in the index. -/
structure GPred (X : Type) where
  P : X → Nat → Tree → Prop
  mono : ∀ {x n t}, P x (n + 1) t → P x n t

/-- Entailment: one tree turns realizers of `φ` into realizers of `ψ`,
uniformly in the point and in the index. -/
def GEnt {X : Type} (φ ψ : GPred X) : Prop :=
  ∃ e, ∀ x n a, φ.P x n a → ∃ b, Eval e a b ∧ ψ.P x n b

theorem GEnt.refl {X : Type} (φ : GPred X) : GEnt φ φ :=
  ⟨idT, fun _ _ a ha => ⟨a, idT_eval a, ha⟩⟩

theorem GEnt.trans {X : Type} {φ ψ χ : GPred X} (h1 : GEnt φ ψ) (h2 : GEnt ψ χ) :
    GEnt φ χ := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨compT g f, fun x n a ha => ?_⟩
  obtain ⟨b, hb, hψ⟩ := hf x n a ha
  obtain ⟨c, hc, hχ⟩ := hg x n b hψ
  exact ⟨c, lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hb) hc), hχ⟩

namespace GPred
variable {X Y Z : Type}

theorem mono_le (φ : GPred X) {x : X} {m n : Nat} {t : Tree} (h : m ≤ n) (ht : φ.P x n t) :
    φ.P x m t := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact ht
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact ih (by omega) (φ.mono ht)
    · rw [Nat.le_antisymm h hge]; exact ht

/-- The predicate on `X × ℕ` underlying a guarded predicate. -/
def flat (φ : GPred X) : RPred (X × Nat) := fun p => φ.P p.1 p.2

/-- The fibre over `X` is a full sub-preorder of the realizability fibre over
`X × ℕ`. -/
theorem gent_iff_flat (φ ψ : GPred X) : GEnt φ ψ ↔ Ent φ.flat ψ.flat :=
  ⟨fun ⟨e, he⟩ => ⟨e, fun p a ha => he p.1 p.2 a ha⟩,
   fun ⟨e, he⟩ => ⟨e, fun x n a ha => he (x, n) a ha⟩⟩

/-! ## The Heyting structure of each fibre -/

def top : GPred X := ⟨fun _ _ _ => True, fun h => h⟩
def bot : GPred X := ⟨fun _ _ _ => False, fun h => h⟩

/-- Conjunction: pairs, at the same index. -/
def conj (φ ψ : GPred X) : GPred X :=
  ⟨fun x n c => ∃ a b, c = fork a b ∧ φ.P x n a ∧ ψ.P x n b,
   fun ⟨a, b, hc, ha, hb⟩ => ⟨a, b, hc, φ.mono ha, ψ.mono hb⟩⟩

/-- Disjunction: tagged realizers, at the same index. -/
def disj (φ ψ : GPred X) : GPred X :=
  ⟨fun x n c => (∃ a, c = fork leaf a ∧ φ.P x n a) ∨ (∃ b, c = fork (stem leaf) b ∧ ψ.P x n b),
   fun h => h.elim (fun ⟨a, hc, ha⟩ => .inl ⟨a, hc, φ.mono ha⟩)
     (fun ⟨b, hc, hb⟩ => .inr ⟨b, hc, ψ.mono hb⟩)⟩

/-- **Kripke implication.** At index `n`, `e` turns realizers of `φ` into
realizers of `ψ` at every index `m ≤ n`. -/
def imp (φ ψ : GPred X) : GPred X :=
  ⟨fun x n e => ∀ m, m ≤ n → ∀ a, φ.P x m a → ∃ b, Eval e a b ∧ ψ.P x m b,
   fun h m hm => h m (by omega)⟩

theorem conj_flat (φ ψ : GPred X) : (conj φ ψ).flat = rand φ.flat ψ.flat := rfl

theorem ent_top (φ : GPred X) : GEnt φ top :=
  ⟨idT, fun _ _ a _ => ⟨a, idT_eval a, trivial⟩⟩

theorem bot_ent (φ : GPred X) : GEnt bot φ :=
  ⟨leaf, fun _ _ _ h => False.elim h⟩

theorem conj_left (φ ψ : GPred X) : GEnt (conj φ ψ) φ :=
  ⟨fstT, by rintro x n c ⟨a, b, rfl, ha, _⟩; exact ⟨a, fstT_eval _ _, ha⟩⟩

theorem conj_right (φ ψ : GPred X) : GEnt (conj φ ψ) ψ :=
  ⟨sndT, by rintro x n c ⟨a, b, rfl, _, hb⟩; exact ⟨b, sndT_eval _ _, hb⟩⟩

theorem conj_intro {χ φ ψ : GPred X} (h1 : GEnt χ φ) (h2 : GEnt χ ψ) :
    GEnt χ (conj φ ψ) := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨lam ρ0 (consE (.app (.const f) (.var none)) (.app (.const g) (.var none))),
    fun x n c hc => ?_⟩
  obtain ⟨a, ha, hφ⟩ := hf x n c hc
  obtain ⟨b, hb, hψ⟩ := hg x n c hc
  exact ⟨fork a b, lam_spec (consE_ev (Ev.app (.const _) (Ev.var none) ha)
    (Ev.app (.const _) (Ev.var none) hb)), a, b, rfl, hφ, hψ⟩

theorem disj_inl (φ ψ : GPred X) : GEnt φ (disj φ ψ) :=
  ⟨stem leaf, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, .inl ⟨a, rfl, ha⟩⟩⟩

theorem disj_inr (φ ψ : GPred X) : GEnt ψ (disj φ ψ) :=
  ⟨stem (stem leaf), fun _ _ b hb => ⟨fork (stem leaf) b, Eval.stem _ _, .inr ⟨b, rfl, hb⟩⟩⟩

theorem disj_elim {φ ψ χ : GPred X} (h1 : GEnt φ χ) (h2 : GEnt ψ χ) :
    GEnt (disj φ ψ) χ := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨lam ρ0 (.app (.app (tri (.const f) (.const (fork leaf g)) (.const leaf))
    (.app (.const fstT) (.var none))) (.app (.const sndT) (.var none))), fun x n c hc => ?_⟩
  rcases hc with ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩
  · obtain ⟨r, hr, hχ⟩ := hf x n a ha
    exact ⟨r, lam_spec (Ev.app
      (Ev.app (tri_ev (.const _) (.const _) (.const _))
        (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (Eval.tleaf _ _ _))
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hr), hχ⟩
  · obtain ⟨r, hr, hχ⟩ := hg x n b hb
    exact ⟨r, lam_spec (Ev.app
      (Ev.app (tri_ev (.const _) (.const _) (.const _))
        (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (Eval.tstem (Eval.k _ _)))
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hr), hχ⟩

/-- **Implication is right adjoint to conjunction.** The Kripke clause is what
makes currying go through: the realizer of `χ` at `n` is still one at every
`m ≤ n`. -/
theorem imp_adj (χ φ ψ : GPred X) : GEnt (conj χ φ) ψ ↔ GEnt χ (imp φ ψ) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨curryT e, fun x n c hc => ⟨curryAt e c, curry_eval e c, fun m hm a ha => ?_⟩⟩
    obtain ⟨b, hb, hψ⟩ := he x m (fork c a) ⟨c, a, rfl, χ.mono_le hm hc, ha⟩
    exact ⟨b, (curry_beta _ _ _ _).mpr hb, hψ⟩
  · rintro ⟨g, hg⟩
    refine ⟨uncurryT g, ?_⟩
    rintro x n p ⟨c, a, rfl, hc, ha⟩
    obtain ⟨m, hm, himp⟩ := hg x n c hc
    obtain ⟨b, hb, hψ⟩ := himp n (Nat.le_refl n) a ha
    exact ⟨b, lam_spec (Ev.app
      (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) hm)
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hb), hψ⟩

/-! ## Reindexing and its adjoints -/

/-- Reindexing along a function, pointwise in the index. -/
def reindex (f : X → Y) (ψ : GPred Y) : GPred X := ⟨fun x => ψ.P (f x), fun h => ψ.mono h⟩

theorem reindex_mono (f : X → Y) {ψ ψ' : GPred Y} (h : GEnt ψ ψ') :
    GEnt (reindex f ψ) (reindex f ψ') := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x n a ha => he (f x) n a ha⟩

/-- Existential quantification along `f`. -/
def ex (f : X → Y) (φ : GPred X) : GPred Y :=
  ⟨fun y n a => ∃ x, f x = y ∧ φ.P x n a, fun ⟨x, hx, ha⟩ => ⟨x, hx, φ.mono ha⟩⟩

/-- Universal quantification along `f`, with a dummy argument as in
`Tree.rall`. -/
def all (f : X → Y) (φ : GPred X) : GPred Y :=
  ⟨fun y n e => ∀ x, f x = y → ∀ c : Tree, ∃ b, Eval e c b ∧ φ.P x n b,
   fun h x hx c => by
     obtain ⟨b, hb, hφ⟩ := h x hx c
     exact ⟨b, hb, φ.mono hφ⟩⟩

/-- **Existential quantification is left adjoint to reindexing.** -/
theorem ex_adj (f : X → Y) (φ : GPred X) (ψ : GPred Y) :
    GEnt (ex f φ) ψ ↔ GEnt φ (reindex f ψ) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x n a ha => he (f x) n a ⟨x, rfl, ha⟩⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    rintro y n a ⟨x, rfl, ha⟩
    exact he x n a ha

/-- **Universal quantification is right adjoint to reindexing.** -/
theorem all_adj (f : X → Y) (φ : GPred X) (ψ : GPred Y) :
    GEnt (reindex f ψ) φ ↔ GEnt ψ (all f φ) := by
  constructor
  · rintro ⟨e, he⟩
    let dE : Expr (Option (Option Empty)) := .app (.const e) (.var (some none))
    refine ⟨lam ρ0 (abs dE), fun y n a ha =>
      ⟨lam (ext ρ0 a) dE, lam_spec (lam_ev _ _), ?_⟩⟩
    rintro x rfl c
    obtain ⟨b, hb, hφ⟩ := he x n a ha
    exact ⟨b, lam_spec (Ev.app (.const _) (Ev.var (some none)) hb), hφ⟩
  · rintro ⟨g, hg⟩
    refine ⟨lam ρ0 (.app (.app (.const g) (.var none)) (.const leaf)), fun x n a ha => ?_⟩
    obtain ⟨m, hm, hall⟩ := hg (f x) n a ha
    obtain ⟨b, hb, hφ⟩ := hall x rfl leaf
    exact ⟨b, lam_spec (Ev.app (Ev.app (.const _) (Ev.var none) hm) (.const _) hb), hφ⟩

/-- **Beck–Chevalley for ∃**, across a pullback square, at every index. -/
theorem ex_beck_chevalley (f : X → Y) (g : Z → Y) (φ : GPred X) (z : Z) (n : Nat)
    (a : Tree) :
    (reindex g (ex f φ)).P z n a
      ↔ (ex (fun p : {p : X × Z // f p.1 = g p.2} => p.1.2)
          (reindex (fun p : {p : X × Z // f p.1 = g p.2} => p.1.1) φ)).P z n a := by
  constructor
  · rintro ⟨x, hx, ha⟩
    exact ⟨⟨(x, z), hx⟩, rfl, ha⟩
  · rintro ⟨⟨⟨x, z'⟩, hp⟩, rfl, ha⟩
    exact ⟨x, hp, ha⟩

/-- **Beck–Chevalley for ∀.** -/
theorem all_beck_chevalley (f : X → Y) (g : Z → Y) (φ : GPred X) (z : Z) (n : Nat)
    (e : Tree) :
    (reindex g (all f φ)).P z n e
      ↔ (all (fun p : {p : X × Z // f p.1 = g p.2} => p.1.2)
          (reindex (fun p : {p : X × Z // f p.1 = g p.2} => p.1.1) φ)).P z n e := by
  constructor
  · rintro h ⟨⟨x, z'⟩, hp⟩ rfl c
    exact h x hp c
  · intro h x hx c
    exact h ⟨(x, z), hx⟩ rfl c

/-- The generic predicate, on the set of step-indexed types. -/
def generic : GPred SType := ⟨fun A n a => A.P n a, fun h => SType.mono _ h⟩

/-- The step-indexed type of a predicate at a point. -/
def toSType (φ : GPred X) (x : X) : SType := ⟨φ.P x, φ.mono⟩

/-- **Every predicate is a reindexing of the generic one.** -/
theorem generic_spec (φ : GPred X) : reindex (toSType φ) generic = φ := rfl

/-! ## Suspension, shift, and the later modality -/

/-- Suspension: a realizer is a tree that, applied to a leaf, returns a
realizer of `φ`. -/
def thunk (φ : GPred X) : GPred X :=
  ⟨fun x n t => ∃ b, Eval t leaf b ∧ φ.P x n b, fun ⟨b, hb, h⟩ => ⟨b, hb, φ.mono h⟩⟩

/-- The plain index shift: at `n`, a realizer of `φ` at every smaller index.
At `0` every tree realizes it. -/
def shift (φ : GPred X) : GPred X :=
  ⟨fun x n t => ∀ m, m < n → φ.P x m t, fun h m hm => h m (by omega)⟩

/-- **Later.** The shift of the suspension: at `n`, a tree that, applied to
a leaf, returns a realizer of `φ` at every smaller index. At `0` every tree
realizes it. -/
def later (φ : GPred X) : GPred X := shift (thunk φ)

/-- Forcing a suspension. -/
def forceT : Tree := lam ρ0 (.app (.var none) (.const leaf))

theorem thunk_ent (φ : GPred X) : GEnt (thunk φ) φ :=
  ⟨forceT, fun _ _ _ ⟨b, hb, h⟩ => ⟨b, lam_spec (Ev.app (Ev.var none) (.const _) hb), h⟩⟩

theorem ent_thunk (φ : GPred X) : GEnt φ (thunk φ) :=
  ⟨kT, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, a, Eval.k _ _, ha⟩⟩

theorem reindex_later (f : X → Y) (φ : GPred Y) :
    reindex f (later φ) = later (reindex f φ) := rfl

/-- **Next**: `φ ⊢ ▷φ`. -/
theorem next (φ : GPred X) : GEnt φ (later φ) :=
  ⟨kT, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, fun _ hm =>
    ⟨a, Eval.k _ _, φ.mono_le (Nat.le_of_lt hm) ha⟩⟩⟩

/-- The plain shift entails `later`. -/
theorem shift_later (φ : GPred X) : GEnt (shift φ) (later φ) :=
  ⟨kT, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, fun m hm => ⟨a, Eval.k _ _, ha m hm⟩⟩⟩

/-- `λt. λ_. e (t △)`. -/
def laterMapT (e : Tree) : Tree :=
  lam ρ0 (abs (.app (.const e) (.app (.var (some none)) (.const leaf))))

/-- **`▷` is monotone.** The realizer never forces its argument; it builds a
suspension that does. -/
theorem later_mono {φ ψ : GPred X} (h : GEnt φ ψ) : GEnt (later φ) (later ψ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨laterMapT e, fun x n t ht => ⟨_, lam_spec (lam_ev _ _), fun m hm => ?_⟩⟩
  obtain ⟨a, ha, hφ⟩ := ht m hm
  obtain ⟨b, hb, hψ⟩ := he x m a hφ
  exact ⟨b, lam_spec (Ev.app (.const _) (Ev.app (Ev.var (some none)) (.const _) ha) hb), hψ⟩

/-- **`▷` preserves conjunction**, one way. -/
theorem later_conj (φ ψ : GPred X) : GEnt (later (conj φ ψ)) (conj (later φ) (later ψ)) := by
  refine ⟨lam ρ0 (consE (abs (.app (.const fstT) (.app (.var (some none)) (.const leaf))))
      (abs (.app (.const sndT) (.app (.var (some none)) (.const leaf))))),
    fun x n t ht => ⟨_, lam_spec (consE_ev (lam_ev _ _) (lam_ev _ _)), _, _, rfl,
      fun m hm => ?_, fun m hm => ?_⟩⟩
  · obtain ⟨c, hc, a, b, rfl, ha, _⟩ := ht m hm
    exact ⟨a, lam_spec (Ev.app (.const _) (Ev.app (Ev.var (some none)) (.const _) hc)
      (fstT_eval _ _)), ha⟩
  · obtain ⟨c, hc, a, b, rfl, _, hb⟩ := ht m hm
    exact ⟨b, lam_spec (Ev.app (.const _) (Ev.app (Ev.var (some none)) (.const _) hc)
      (sndT_eval _ _)), hb⟩

/-- **`▷` preserves conjunction**, the other way. -/
theorem conj_later (φ ψ : GPred X) : GEnt (conj (later φ) (later ψ)) (later (conj φ ψ)) := by
  refine ⟨lam ρ0 (abs (consE
      (.app (.app (.const fstT) (.var (some none))) (.const leaf))
      (.app (.app (.const sndT) (.var (some none))) (.const leaf)))), ?_⟩
  rintro x n p ⟨u, v, rfl, hu, hv⟩
  refine ⟨_, lam_spec (lam_ev _ _), fun m hm => ?_⟩
  obtain ⟨a, ha, hφ⟩ := hu m hm
  obtain ⟨b, hb, hψ⟩ := hv m hm
  exact ⟨fork a b, lam_spec (consE_ev
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (fstT_eval _ _)) (.const _) ha)
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (sndT_eval _ _)) (.const _) hb)),
    a, b, rfl, hφ, hψ⟩

/-- **K**: `▷(φ ⇒ ψ) ∧ ▷φ ⊢ ▷ψ`. -/
theorem later_K (φ ψ : GPred X) : GEnt (conj (later (imp φ ψ)) (later φ)) (later ψ) := by
  refine ⟨lam ρ0 (abs (.app
      (.app (.app (.const fstT) (.var (some none))) (.const leaf))
      (.app (.app (.const sndT) (.var (some none))) (.const leaf)))), ?_⟩
  rintro x n p ⟨u, v, rfl, hu, hv⟩
  refine ⟨_, lam_spec (lam_ev _ _), fun m hm => ?_⟩
  obtain ⟨g, hg, himp⟩ := hu m hm
  obtain ⟨a, ha, hφ⟩ := hv m hm
  obtain ⟨b, hb, hψ⟩ := himp m (Nat.le_refl m) a hφ
  exact ⟨b, lam_spec (Ev.app
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (fstT_eval _ _)) (.const _) hg)
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (sndT_eval _ _)) (.const _) ha) hb), hψ⟩

/-- **4**: `▷φ ⊢ ▷▷φ`. -/
theorem later_four (φ : GPred X) : GEnt (later φ) (later (later φ)) :=
  ⟨kT, fun _ _ t ht => ⟨fork leaf t, Eval.stem _ _, fun _ hm =>
    ⟨t, Eval.k _ _, (later φ).mono_le (Nat.le_of_lt hm) ht⟩⟩⟩

/-- **`▷` is not trivial**: `▷⊥ ⊢ ⊥` fails, at index `0`. -/
theorem not_later_bot : ¬ GEnt (later (bot : GPred Unit)) bot := by
  rintro ⟨e, he⟩
  obtain ⟨_, _, h⟩ := he () 0 leaf (fun m hm => absurd hm (Nat.not_lt_zero m))
  exact h

/-! ## The Löb rule, realized by one tree -/

/-- `e x`, under the binders `e`, `x`, `v`. -/
def lobBody : Expr (Option (Option (Option Empty))) :=
  .app (.var (some (some none))) (.var (some none))

/-- The Löb realizer `λe. e (fixT (λx. λv. e x))`. It passes `e` the fixed
point of `λx. λv. e x`, a suspension that runs `e` on itself when forced.
Building it never forces it, so the realizer is safe under eager evaluation. -/
def lobT : Tree := lam ρ0 (.app (.var none) (.app (.const fixT) (abs (abs lobBody))))

/-- Forcing the suspension runs `e` on it. -/
theorem lob_fold {e r : Tree} (h : Eval e (fixOf (lam (ext ρ0 e) (abs lobBody))) r) :
    Eval (fixOf (lam (ext ρ0 e) (abs lobBody))) leaf r :=
  fixT_fold (lam_spec (lam_ev _ _)) (lam_spec (Ev.app (Ev.var _) (Ev.var _) h))

/-- **The Löb rule, pointwise.** Whatever realizes `▷φ ⇒ φ` at `n`, `lobT`
turns it into a realizer of `φ` at `n`. -/
theorem lob_spec (φ : GPred X) {x : X} {n : Nat} {e : Tree} (he : (imp (later φ) φ).P x n e) :
    ∃ b, Eval lobT e b ∧ φ.P x n b := by
  have key : ∀ m, m ≤ n →
      ∃ b, Eval e (fixOf (lam (ext ρ0 e) (abs lobBody))) b ∧ φ.P x m b := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro hm
      refine he m hm _ ?_
      intro k hk
      obtain ⟨b, hb, hφ⟩ := ih k hk (by omega)
      exact ⟨b, lob_fold hb, hφ⟩
  obtain ⟨b, hb, hφ⟩ := key n (Nat.le_refl n)
  exact ⟨b, lam_spec (Ev.app (Ev.var none)
    (Ev.app (.const _) (lam_ev _ _) (fixT_eval _)) hb), hφ⟩

/-- **The Löb rule as an entailment**: `(▷φ ⇒ φ) ⊢ φ`, realized by `lobT`
for every `φ`. -/
theorem lob (φ : GPred X) : GEnt (imp (later φ) φ) φ :=
  ⟨lobT, fun _ _ _ he => lob_spec φ he⟩

/-- **The Löb axiom is valid**: `⊤ ⊢ (▷φ ⇒ φ) ⇒ φ`. -/
theorem lob_valid (φ : GPred X) : GEnt top (imp (imp (later φ) φ) φ) :=
  (imp_adj _ _ _).mp ((conj_right _ _).trans (lob φ))

/-- **The Löb rule**: if `χ ∧ ▷φ ⊢ φ` then `χ ⊢ φ`. -/
theorem lob_rule {χ φ : GPred X} (h : GEnt (conj χ (later φ)) φ) : GEnt χ φ :=
  ((imp_adj _ _ _).mp h).trans (lob φ)

/-- **GL's form**: `▷(▷φ ⇒ φ) ⊢ ▷φ`. -/
theorem lob_GL (φ : GPred X) : GEnt (later (imp (later φ) φ)) (later φ) :=
  later_mono (lob φ)

/-! ## Why not the plain shift -/

theorem stem_ne_self : ∀ t : Tree, stem t ≠ t
  | leaf => fun h => by cases h
  | stem t => fun h => stem_ne_self t (Tree.stem.inj h)
  | fork _ _ => fun h => by cases h

/-- `λself. λ_. △ (r self)`. -/
def diagStep (r : Tree) : Tree :=
  lam ρ0 (abs (.app (.const leaf) (.app (.const r) (.var (some none)))))

/-- **No tree forces every suspension and still terminates.** No `r` is
total and returns the value of `t △` whenever there is one: the fixed point
of `λself. λ_. △ (r self)` would return `△ v` for the `v` that `r` returns on
it. -/
theorem no_total_force :
    ¬ ∃ r, (∀ t, ∃ v, Eval r t v) ∧ ∀ t w, Eval t leaf w → Eval r t w := by
  rintro ⟨r, htot, hext⟩
  obtain ⟨v, hv⟩ := htot (fixOf (diagStep r))
  have hd : Eval (fixOf (diagStep r)) leaf (stem v) :=
    fixT_fold (lam_spec (lam_ev _ _))
      (lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var _) hv) (Eval.leaf _)))
  exact stem_ne_self v ((hext _ _ hd).det hv)

/-- The predicate on trees realized only by the point itself. -/
def codePred : GPred Tree := ⟨fun x _ b => b = x, id⟩

/-- **The plain shift is not monotone.** `thunk codePred ⊢ codePred`, by
forcing, but `shift (thunk codePred) ⊢ shift codePred` fails: at index `0`
the realizer must terminate on every tree, at index `1` it must force. -/
theorem shift_not_mono :
    GEnt (thunk codePred) codePred ∧ ¬ GEnt (shift (thunk codePred)) (shift codePred) := by
  refine ⟨thunk_ent _, ?_⟩
  rintro ⟨r, hr⟩
  apply no_total_force
  refine ⟨r, fun t => ?_, fun t w hw => ?_⟩
  · obtain ⟨b, hb, _⟩ := hr leaf 0 t (fun m hm => absurd hm (Nat.not_lt_zero m))
    exact ⟨b, hb⟩
  · obtain ⟨b, hb, hP⟩ := hr w 1 t (fun _ _ => ⟨w, hw, rfl⟩)
    have e : b = w := hP 0 Nat.zero_lt_one
    subst e
    exact hb

/-- So `later` is strictly weaker than the plain shift. -/
theorem later_not_shift : ¬ GEnt (later codePred) (shift codePred) :=
  shift_not_mono.2

/-- The number of `stem`s on the outside of a tree. -/
def nstem : Tree → Nat
  | stem t => nstem t + 1
  | _ => 0

/-- At index `n`, the trees with at least `n` outer `stem`s. -/
def heightPred : GPred Unit := ⟨fun _ n t => n ≤ nstem t, fun h => by omega⟩

/-- A leaf realizes `shift heightPred ⇒ heightPred` at every index: it adds
a `stem`. -/
theorem leaf_shift_step (n : Nat) : (imp (shift heightPred) heightPred).P () n leaf := by
  intro m _ a ha
  refine ⟨stem a, Eval.leaf _, ?_⟩
  show m ≤ nstem a + 1
  cases m with
  | zero => omega
  | succ k =>
    have : k ≤ nstem a := ha k (by omega)
    omega

/-- **For the plain shift the Löb rule has no uniform realizer.** The
hypothesis `shift heightPred ⇒ heightPred` is realized by a leaf, so a
realizer of the rule would produce one tree with arbitrarily many `stem`s. -/
theorem shift_lob_fails :
    GEnt top (imp (shift heightPred) heightPred)
      ∧ ¬ GEnt (imp (shift heightPred) heightPred) heightPred := by
  refine ⟨⟨fork leaf leaf, fun _ n _ _ => ⟨leaf, Eval.k _ _, leaf_shift_step n⟩⟩, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨b, hb, _⟩ := hL () 0 leaf (leaf_shift_step 0)
  obtain ⟨b', hb', h'⟩ := hL () (nstem b + 1) leaf (leaf_shift_step _)
  cases hb.det hb'
  exact absurd h' (by show ¬ (nstem b + 1 ≤ nstem b); omega)

/-- `e (e (… (e △)))`, with `k + 1` applications. -/
def iterE : Nat → Expr (Option Empty)
  | 0 => .app (.var none) (.const leaf)
  | k + 1 => .app (.var none) (iterE k)

/-- **Index by index, the plain shift has Löb**, with the realizer
`λe. e^{n+1} △` depending on the index. -/
theorem shift_lob_pointwise (φ : GPred X) (n : Nat) :
    ∃ r, ∀ x e, (imp (shift φ) φ).P x n e → ∃ b, Eval r e b ∧ φ.P x n b := by
  refine ⟨lam ρ0 (iterE n), fun x e he => ?_⟩
  have key : ∀ k, k ≤ n → ∃ b, Ev (ext ρ0 e) (iterE k) b ∧ φ.P x k b := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨b, hb, h⟩ := he 0 hk leaf (fun m hm => absurd hm (Nat.not_lt_zero m))
      exact ⟨b, Ev.app (Ev.var none) (.const _) hb, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha, hφ⟩ := ih (by omega)
      obtain ⟨b, hb, h⟩ := he (k + 1) hk a (fun _ hm => φ.mono_le (by omega) hφ)
      exact ⟨b, Ev.app (Ev.var none) ha hb, h⟩
  obtain ⟨b, hb, h⟩ := key n (Nat.le_refl n)
  exact ⟨b, lam_spec hb, h⟩

/-! ## A step count as the clock: function types -/

/-- Dependent function types of `Tree.Guarded`, as a guarded predicate: the
index is a budget of `EvalC` steps. -/
def piPred (A : X → SType) (B : X → Tree → SType) : GPred X :=
  ⟨fun x n f => ((A x).pi (B x)).P n f, fun h => SType.mono _ h⟩

/-- **On function types the plain shift has Löb, realized by `fixT`.** Each
unfolding of the fixed point costs a step, which pays for the `▷`. -/
theorem lob_pi (A : X → SType) (B : X → Tree → SType) :
    GEnt (imp (shift (piPred A B)) (piPred A B)) (piPred A B) :=
  ⟨fixT, fun _ n e he => ⟨fixOf e, fixT_eval e,
    slob_le (N := n) (fun m hm X hX => he m hm X hX) n (Nat.le_refl n)⟩⟩

/-- Dependent function types in disp's units (`SType.piD`), as a guarded
predicate: the index is a budget of disp's steps. -/
def piDPred (A : X → SType) (B : X → Tree → SType) : GPred X :=
  ⟨fun x n f => ((A x).piD (B x)).P n f, fun h => SType.mono _ h⟩

/-- **disp's step count as the clock.** On disp's function types the plain
shift has Löb, realized by `fixT`. -/
theorem lob_piD (A : X → SType) (B : X → Tree → SType) :
    GEnt (imp (shift (piDPred A B)) (piDPred A B)) (piDPred A B) := by
  refine ⟨fixT, fun x n e he => ⟨fixOf e, fixT_eval e, ?_⟩⟩
  refine slob_disp_le (N := n) (fun m hm X hX => ?_) n (Nat.le_refl n)
  obtain ⟨b, hb, h⟩ := he m hm X (fun k hk => ((A x).piD (B x)).mono_le (Nat.le_of_lt hk) hX)
  exact ⟨b, hb.evalD, h⟩

/-! ## The realizability tripos inside: constant predicates -/

/-- A realizability predicate, constant in the index. -/
def ofR (φ : RPred X) : GPred X := ⟨fun x _ a => φ x a, id⟩

/-- **The embedding preserves and reflects entailment.** -/
theorem ofR_ent_iff (φ ψ : RPred X) : GEnt (ofR φ) (ofR ψ) ↔ Ent φ ψ := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x a ha => he x 0 a ha⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun x _ a ha => he x a ha⟩

theorem ofR_top : ofR (rtop : RPred X) = top := rfl
theorem ofR_bot : ofR (rbot : RPred X) = bot := rfl
theorem ofR_conj (φ ψ : RPred X) : ofR (rand φ ψ) = conj (ofR φ) (ofR ψ) := rfl
theorem ofR_disj (φ ψ : RPred X) : ofR (ror φ ψ) = disj (ofR φ) (ofR ψ) := rfl
theorem ofR_reindex (f : X → Y) (ψ : RPred Y) :
    ofR (Tree.reindex f ψ) = reindex f (ofR ψ) := rfl
theorem ofR_ex (f : X → Y) (φ : RPred X) : ofR (rex f φ) = ex f (ofR φ) := rfl
theorem ofR_all (f : X → Y) (φ : RPred X) : ofR (rall f φ) = all f (ofR φ) := rfl

/-- Kripke implication between constant predicates is the implication of the
realizability tripos. -/
theorem ofR_imp (φ ψ : RPred X) (x : X) (n : Nat) (e : Tree) :
    (imp (ofR φ) (ofR ψ)).P x n e ↔ rimp φ ψ x e :=
  ⟨fun h a ha => h n (Nat.le_refl n) a ha, fun h _ _ a ha => h a ha⟩

/-- The limit over the indices: realizers at every index. -/
def lim (φ : GPred X) : RPred X := fun x a => ∀ n, φ.P x n a

/-- **The limit is right adjoint to the embedding.** -/
theorem ofR_adj_lim (ψ : RPred X) (φ : GPred X) : GEnt (ofR ψ) φ ↔ Ent ψ (lim φ) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun x a ha => ?_⟩
    obtain ⟨b, hb, _⟩ := he x 0 a ha
    refine ⟨b, hb, fun n => ?_⟩
    obtain ⟨b', hb', h⟩ := he x n a ha
    cases hb.det hb'
    exact h
  · rintro ⟨e, he⟩
    refine ⟨e, fun x n a ha => ?_⟩
    obtain ⟨b, hb, h⟩ := he x a ha
    exact ⟨b, hb, h n⟩

/-- Evaluation at index `0`. -/
def at0 (φ : GPred X) : RPred X := fun x a => φ.P x 0 a

/-- **Evaluation at `0` is left adjoint to the embedding.** -/
theorem at0_adj_ofR (φ : GPred X) (ψ : RPred X) : Ent (at0 φ) ψ ↔ GEnt φ (ofR ψ) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x n a ha => he x a (φ.mono_le (Nat.zero_le n) ha)⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun x a ha => he x 0 a ha⟩

end GPred
end Tree
end TreeCalculus

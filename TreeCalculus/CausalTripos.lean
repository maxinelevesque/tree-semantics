/-
# A realizability tripos indexed by well-founded causal time

`CPred T X` is a tree-valued predicate downward closed along causal time.
`CEnt` requires one tree uniformly in the point and event. Conjunction and
disjunction use pairs and tags. **`CPred.imp_adj`** proves the Kripke
implication/conjunction adjunction. **`CPred.ex_adj`** and **`CPred.all_adj`**
provide both reindexing adjoints, with Beck–Chevalley.
**`CPred.generic_spec`** supplies a generic predicate on causal tree types.

Not proved here. No tripos-to-topos construction or categorical equivalence
with presheaves is constructed. Suspended later and realized Löb are in
`CausalTriposLater`; the natural-number comparison is in `CausalTriposNat`.
-/
import TreeCalculus.GuardedTripos
import TreeCalculus.CausalCore

namespace TreeCalculus.Causal.Tripos

open Tree Tree.Expr

universe u v w z

/-- A predicate whose realizers persist at every earlier causal event. -/
structure CPred {E : Type u} (T : Time E) (X : Type v) where
  P : X → E → Tree → Prop
  down : ∀ {x d e a}, T.le d e → P x e a → P x d a

/-- One executable tree witnesses entailment at all points and all events. -/
def CEnt {E : Type u} {T : Time E} {X : Type v} (φ ψ : CPred T X) : Prop :=
  ∃ r, ∀ x e a, φ.P x e a → ∃ b, Tree.Eval r a b ∧ ψ.P x e b

theorem CEnt.refl {E : Type u} {T : Time E} {X : Type v} (φ : CPred T X) : CEnt φ φ :=
  ⟨idT, fun _ _ a ha => ⟨a, idT_eval a, ha⟩⟩

theorem CEnt.trans {E : Type u} {T : Time E} {X : Type v} {φ ψ χ : CPred T X} (h1 : CEnt φ ψ) (h2 : CEnt ψ χ) :
    CEnt φ χ := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨compT g f, fun x n a ha => ?_⟩
  obtain ⟨b, hb, hψ⟩ := hf x n a ha
  obtain ⟨c, hc, hχ⟩ := hg x n b hψ
  exact ⟨c, lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hb) hc), hχ⟩

namespace CPred
variable {E : Type u} {T : Time E}
variable {X : Type v} {Y : Type w} {Z : Type z}

/-! ## The Heyting structure of each fibre -/

def top : CPred T X := ⟨fun _ _ _ => True, fun _ h => h⟩
def bot : CPred T X := ⟨fun _ _ _ => False, fun _ h => h⟩

/-- Conjunction: pairs, at the same index. -/
def conj (φ ψ : CPred T X) : CPred T X :=
  ⟨fun x n c => ∃ a b, c = fork a b ∧ φ.P x n a ∧ ψ.P x n b,
   fun h ⟨a, b, hc, ha, hb⟩ => ⟨a, b, hc, φ.down h ha, ψ.down h hb⟩⟩

/-- Disjunction: tagged realizers, at the same index. -/
def disj (φ ψ : CPred T X) : CPred T X :=
  ⟨fun x n c => (∃ a, c = fork leaf a ∧ φ.P x n a) ∨ (∃ b, c = fork (stem leaf) b ∧ ψ.P x n b),
   fun hd h => h.elim (fun ⟨a, hc, ha⟩ => .inl ⟨a, hc, φ.down hd ha⟩)
     (fun ⟨b, hc, hb⟩ => .inr ⟨b, hc, ψ.down hd hb⟩)⟩

/-- **Kripke implication.** At index `n`, `e` turns realizers of `φ` into
realizers of `ψ` at every causal predecessor `m` with `T.le m n`. -/
def imp (φ ψ : CPred T X) : CPred T X :=
  ⟨fun x n e => ∀ m, T.le m n → ∀ a, φ.P x m a → ∃ b, Eval e a b ∧ ψ.P x m b,
   fun hd h m hm => h m (T.le_trans hm hd)⟩

theorem ent_top (φ : CPred T X) : CEnt φ top :=
  ⟨idT, fun _ _ a _ => ⟨a, idT_eval a, trivial⟩⟩

theorem bot_ent (φ : CPred T X) : CEnt bot φ :=
  ⟨leaf, fun _ _ _ h => False.elim h⟩

theorem conj_left (φ ψ : CPred T X) : CEnt (conj φ ψ) φ :=
  ⟨fstT, by rintro x n c ⟨a, b, rfl, ha, _⟩; exact ⟨a, fstT_eval _ _, ha⟩⟩

theorem conj_right (φ ψ : CPred T X) : CEnt (conj φ ψ) ψ :=
  ⟨sndT, by rintro x n c ⟨a, b, rfl, _, hb⟩; exact ⟨b, sndT_eval _ _, hb⟩⟩

theorem conj_intro {χ φ ψ : CPred T X} (h1 : CEnt χ φ) (h2 : CEnt χ ψ) :
    CEnt χ (conj φ ψ) := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨lam ρ0 (consE (.app (.const f) (.var none)) (.app (.const g) (.var none))),
    fun x n c hc => ?_⟩
  obtain ⟨a, ha, hφ⟩ := hf x n c hc
  obtain ⟨b, hb, hψ⟩ := hg x n c hc
  exact ⟨fork a b, lam_spec (consE_ev (Ev.app (.const _) (Ev.var none) ha)
    (Ev.app (.const _) (Ev.var none) hb)), a, b, rfl, hφ, hψ⟩

theorem disj_inl (φ ψ : CPred T X) : CEnt φ (disj φ ψ) :=
  ⟨stem leaf, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, .inl ⟨a, rfl, ha⟩⟩⟩

theorem disj_inr (φ ψ : CPred T X) : CEnt ψ (disj φ ψ) :=
  ⟨stem (stem leaf), fun _ _ b hb => ⟨fork (stem leaf) b, Eval.stem _ _, .inr ⟨b, rfl, hb⟩⟩⟩

theorem disj_elim {φ ψ χ : CPred T X} (h1 : CEnt φ χ) (h2 : CEnt ψ χ) :
    CEnt (disj φ ψ) χ := by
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
causal predecessor `m` with `T.le m n`. -/
theorem imp_adj (χ φ ψ : CPred T X) : CEnt (conj χ φ) ψ ↔ CEnt χ (imp φ ψ) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨curryT e, fun x n c hc => ⟨curryAt e c, curry_eval e c, fun m hm a ha => ?_⟩⟩
    obtain ⟨b, hb, hψ⟩ := he x m (fork c a) ⟨c, a, rfl, χ.down hm hc, ha⟩
    exact ⟨b, (curry_beta _ _ _ _).mpr hb, hψ⟩
  · rintro ⟨g, hg⟩
    refine ⟨uncurryT g, ?_⟩
    rintro x n p ⟨c, a, rfl, hc, ha⟩
    obtain ⟨m, hm, himp⟩ := hg x n c hc
    obtain ⟨b, hb, hψ⟩ := himp n (T.le_refl n) a ha
    exact ⟨b, lam_spec (Ev.app
      (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) hm)
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hb), hψ⟩

/-! ## Reindexing and its adjoints -/

/-- Reindexing along a function, pointwise in the index. -/
def reindex (f : X → Y) (ψ : CPred T Y) : CPred T X := ⟨fun x => ψ.P (f x), fun hd h => ψ.down hd h⟩

theorem reindex_mono (f : X → Y) {ψ ψ' : CPred T Y} (h : CEnt ψ ψ') :
    CEnt (reindex f ψ) (reindex f ψ') := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x n a ha => he (f x) n a ha⟩

/-- Reindexing along the identity fixes predicates. -/
theorem reindex_id (φ : CPred T X) : reindex (fun x : X => x) φ = φ := rfl

/-- Reindexing composes by substitution. -/
theorem reindex_comp (f : X → Y) (g : Y → Z) (φ : CPred T Z) :
    reindex f (reindex g φ) = reindex (fun x => g (f x)) φ := rfl

theorem reindex_top (f : X → Y) : reindex f (top : CPred T Y) = top := rfl
theorem reindex_bot (f : X → Y) : reindex f (bot : CPred T Y) = bot := rfl

theorem reindex_conj (f : X → Y) (φ ψ : CPred T Y) :
    reindex f (conj φ ψ) = conj (reindex f φ) (reindex f ψ) := rfl

theorem reindex_disj (f : X → Y) (φ ψ : CPred T Y) :
    reindex f (disj φ ψ) = disj (reindex f φ) (reindex f ψ) := rfl

/-- Substitution preserves Kripke implication exactly. -/
theorem reindex_imp (f : X → Y) (φ ψ : CPred T Y) :
    reindex f (imp φ ψ) = imp (reindex f φ) (reindex f ψ) := rfl

/-- Existential quantification along `f`. -/
def ex (f : X → Y) (φ : CPred T X) : CPred T Y :=
  ⟨fun y n a => ∃ x, f x = y ∧ φ.P x n a, fun hd ⟨x, hx, ha⟩ => ⟨x, hx, φ.down hd ha⟩⟩

/-- Universal quantification along `f`, with a dummy argument as in
`Tree.rall`. -/
def all (f : X → Y) (φ : CPred T X) : CPred T Y :=
  ⟨fun y n e => ∀ x, f x = y → ∀ c : Tree, ∃ b, Eval e c b ∧ φ.P x n b,
   fun hd h x hx c => by
     obtain ⟨b, hb, hφ⟩ := h x hx c
     exact ⟨b, hb, φ.down hd hφ⟩⟩

/-- **Existential quantification is left adjoint to reindexing.** -/
theorem ex_adj (f : X → Y) (φ : CPred T X) (ψ : CPred T Y) :
    CEnt (ex f φ) ψ ↔ CEnt φ (reindex f ψ) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x n a ha => he (f x) n a ⟨x, rfl, ha⟩⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    rintro y n a ⟨x, rfl, ha⟩
    exact he x n a ha

/-- **Universal quantification is right adjoint to reindexing.** -/
theorem all_adj (f : X → Y) (φ : CPred T X) (ψ : CPred T Y) :
    CEnt (reindex f ψ) φ ↔ CEnt ψ (all f φ) := by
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
theorem ex_beck_chevalley (f : X → Y) (g : Z → Y) (φ : CPred T X) (z : Z) (n : E)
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
theorem all_beck_chevalley (f : X → Y) (g : Z → Y) (φ : CPred T X) (z : Z) (n : E)
    (e : Tree) :
    (reindex g (all f φ)).P z n e
      ↔ (all (fun p : {p : X × Z // f p.1 = g p.2} => p.1.2)
          (reindex (fun p : {p : X × Z // f p.1 = g p.2} => p.1.1) φ)).P z n e := by
  constructor
  · rintro h ⟨⟨x, z'⟩, hp⟩ rfl c
    exact h x hp c
  · intro h x hx c
    exact h ⟨(x, z), hx⟩ rfl c

/-- A causal tree type, used as the classifier carrier. -/
abbrev CType (T : Time E) := Causal.Pred T Tree

/-- The generic predicate evaluates a causal tree type. -/
def generic : CPred T (CType T) where
  P A e a := A.holds e a
  down h p := Causal.Pred.down _ h p

/-- The causal tree type at a point of a predicate. -/
def toCType (φ : CPred T X) (x : X) : CType T := ⟨φ.P x, φ.down⟩

/-- Every causal realizability predicate is a reindexing of the generic one. -/
theorem generic_spec (φ : CPred T X) : reindex (toCType φ) generic = φ := rfl

end CPred
end TreeCalculus.Causal.Tripos

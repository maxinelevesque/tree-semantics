/-
# Least tree-reflexive objects are sensible

`TreeReflexive` asks that application be *a* fixed point of the evaluator's
equations. `TreeCalculus.NonLeast` shows that a non-least one can have a theory
that is not sensible. This module shows that the least ones cannot: in every
tree-reflexive object whose application is the least fixed point, closed terms
without a head normal form denote `c ⊥`, and the closed theory is exactly
lazy-tree equality.

The setting is an ω-complete partial order on the carrier (`OmegaCPO`, defined
here in the minimal form needed, since the core does not use Mathlib). A
tree-reflexive object is continuous (`TreeReflexive.Cont`) when `c ⊥` is the
least element and `c`, `d` are monotone and preserve least upper bounds of
increasing sequences, for the evident order on `Shape U` (`⊥` below everything,
constructors compared componentwise). These conditions concern `c` and `d`
only. It is least (`TreeReflexive.IsLeast`) when moreover application is the
supremum of the Kleene approximants `app₀ = const (c ⊥)`, `appₙ₊₁ = Φ appₙ`,
where `Φ` unfolds the evaluator equations once. For a continuous object this is
the same as application being the least fixed point of the equations
(`TreeReflexive.Cont.isLeast_iff`), and the least one always exists
(`TreeReflexive.Cont.leastReflexive`).

The proof of sensibility is adequacy by approximation. Only `d ∘ c = id` is
needed to see that on finite partial trees, read in `U` through `c`, the
approximants compute the approximate application `PT.papp` of the lazy-tree
model (`Kleene.approx_emb`). Continuity then gives that the denotation of a
term is the supremum of its finite approximants `Tm.sem n t`, read in `U`
(`TreeReflexive.IsLeast.interp_eq_sup`), and `Tm.sem_ne_bot_iff` does the rest.

* `OmegaCPO`, `Shape.Le`                 ω-cpos; the order on shapes
* `Kleene.step`, `Kleene.approx`, `Kleene.emb`   `Φ`, its approximants, finite elements
* `Kleene.approx_emb`                    on finite elements the approximants are `PT.papp`
* `TreeReflexive.Cont`                   `c ⊥` least, `c` and `d` monotone and continuous
* `TreeReflexive.Cont.approx_le_fix`     every fixed point of `Φ` is above every approximant
* `TreeReflexive.Cont.approx_cont`       the approximants are continuous, jointly
* `TreeReflexive.IsLeast`                application is the supremum of the approximants
* `TreeReflexive.IsLeast.app_le`, `TreeReflexive.IsLeast.app_unique`
                                         it is the least fixed point, so determined by `c`, `d`
* `TreeReflexive.Cont.kleene_step`, `TreeReflexive.Cont.leastReflexive`,
  **`TreeReflexive.Cont.isLeast_iff`**   Kleene's theorem: the least fixed point exists, and
                                         being least is being below every fixed point
* **`TreeReflexive.IsLeast.interp_eq_sup`**   a denotation is the supremum of its approximants
* **`TreeReflexive.IsLeast.interp_not_hnf`**  a term without head normal form denotes `c ⊥`
* **`Tm.least_interp_iff`**              at the `⊥` assignment, equal denotation is lazy-tree
                                         equality, on terms with any variables
* **`Tm.least_not_hnf`**, **`Tm.least_sensible`**, `Tm.least_le_bt`
                                         the closed theory is sensible, so (by
                                         `Tm.sensible_le_bt`) inside lazy-tree equality
* **`Tm.least_closed_iff`**, `Tm.least_closed_lazy`
                                         the closed theory is exactly lazy-tree equality; no
                                         bijectivity of `c` is needed
* `TreeReflexive.cont_of_iso`            a surjective order embedding `c` is continuous
* `Lazy.cpo`, `Lazy.c_incl_iff`          lazy trees under inclusion; `c` is an order embedding
* **`Lazy.treeReflexive_isLeast`**       the lazy trees are a least tree-reflexive object
* `Lazy.easyReflexive_cont`, **`Lazy.easyReflexive_not_isLeast`**, **`Lazy.easyReflexive_not_least`**
                                         `Lazy.easyReflexive` is continuous but not least, for
                                         inclusion and for every ω-cpo on the lazy trees: the
                                         leastness of application cannot be dropped

Not proved here: anything about open terms beyond the `⊥` assignment (under
other assignments a term without head normal form, such as `x △`, need not
denote `c ⊥`); a version for directed-complete orders or for orders that are
not partial; whether continuity of `c` and `d` can be weakened, for instance to
monotonicity alone (I have no counterexample); a characterization of all
non-least fixed points on the lazy trees, or of which non-sensible theories
they give; and the comparison of `OmegaCPO` with Mathlib's
`OmegaCompletePartialOrder`, which it is a special case of in substance but to
which no bridge is built.
-/
import TreeCalculus.NonLeast

namespace TreeCalculus

universe u v

/-! ## ω-complete partial orders, in the minimal form used here -/

/-- An ω-complete partial order: a partial order in which every increasing
sequence has a least upper bound. `sup` may take any value on sequences that
are not increasing. -/
structure OmegaCPO (U : Type u) where
  le : U → U → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  sup : (Nat → U) → U
  le_sup : ∀ {x : Nat → U}, (∀ k, le (x k) (x (k + 1))) → ∀ k, le (x k) (sup x)
  sup_le : ∀ {x : Nat → U} {y : U}, (∀ k, le (x k) (x (k + 1))) → (∀ k, le (x k) y) →
    le (sup x) y

namespace OmegaCPO
variable {U : Type u} (O : OmegaCPO U)

/-- An increasing sequence. -/
def Chain (x : Nat → U) : Prop := ∀ k, O.le (x k) (x (k + 1))

theorem Chain.mono {O : OmegaCPO U} {x : Nat → U} (hx : O.Chain x) {i j : Nat} (h : i ≤ j) :
    O.le (x i) (x j) := by
  induction h with
  | refl => exact O.le_refl _
  | step _ ih => exact O.le_trans ih (hx _)

theorem chain_const (a : U) : O.Chain (fun _ => a) := fun _ => O.le_refl a

theorem sup_const (a : U) : O.sup (fun _ => a) = a :=
  O.le_antisymm (O.sup_le (O.chain_const a) (fun _ => O.le_refl a)) (O.le_sup (O.chain_const a) 0)

theorem le_sup_of_le {x : Nat → U} (hx : O.Chain x) {a : U} (k : Nat) (h : O.le a (x k)) :
    O.le a (O.sup x) :=
  O.le_trans h (O.le_sup hx k)

/-- Comparison of suprema, only from some index on. -/
theorem sup_le_sup_of_eventually {x y : Nat → U} (hx : O.Chain x) (hy : O.Chain y) (K : Nat)
    (h : ∀ k, K ≤ k → O.le (x k) (y k)) : O.le (O.sup x) (O.sup y) := by
  apply O.sup_le hx
  intro k
  exact O.le_trans (hx.mono (Nat.le_add_right k K))
    (O.le_sup_of_le hy (k + K) (h _ (Nat.le_add_left K k)))

theorem sup_le_sup {x y : Nat → U} (hx : O.Chain x) (hy : O.Chain y)
    (h : ∀ k, O.le (x k) (y k)) : O.le (O.sup x) (O.sup y) :=
  O.sup_le_sup_of_eventually hx hy 0 (fun k _ => h k)

end OmegaCPO

/-! ## The order on shapes -/

/-- The evident order on `Shape U`: `⊥` is below everything, and the
constructors are compared componentwise. -/
inductive Shape.Le {U : Type u} (le : U → U → Prop) : Shape U → Shape U → Prop where
  | bot (s : Shape U) : Shape.Le le .bot s
  | leaf : Shape.Le le .leaf .leaf
  | stem {u u' : U} : le u u' → Shape.Le le (.stem u) (.stem u')
  | fork {u v u' v' : U} : le u u' → le v v' → Shape.Le le (.fork u v) (.fork u' v')

namespace Shape
variable {U : Type u} (O : OmegaCPO U)

theorem Le.refl : ∀ s : Shape U, Shape.Le O.le s s
  | .bot => .bot _
  | .leaf => .leaf
  | .stem u => .stem (O.le_refl u)
  | .fork u v => .fork (O.le_refl u) (O.le_refl v)

theorem Le.trans {s t r : Shape U} (h1 : Shape.Le O.le s t) (h2 : Shape.Le O.le t r) :
    Shape.Le O.le s r := by
  cases h1 with
  | bot => exact .bot _
  | leaf => exact h2
  | stem h => cases h2 with | stem h' => exact .stem (O.le_trans h h')
  | fork h1 h2' => cases h2 with | fork h h' => exact .fork (O.le_trans h1 h) (O.le_trans h2' h')

theorem Le.bot_right {le : U → U → Prop} {s : Shape U} (h : Shape.Le le s .bot) : s = .bot := by
  cases h; rfl

/-- The first and second components of a shape, `b` when absent. -/
def fst (b : U) : Shape U → U
  | .stem u => u
  | .fork u _ => u
  | _ => b

def snd (b : U) : Shape U → U
  | .fork _ v => v
  | _ => b

end Shape

/-! ## The Kleene approximants of the evaluator -/

namespace Kleene
variable {U : Type u} (c : Shape U → U) (d : U → Shape U)

/-- The innermost case of the evaluator: a triage `w x y` applied to an
argument of shape `s`. -/
def evalT (f : U → U → U) (w x y : U) : Shape U → U
  | .bot => c .bot
  | .leaf => w
  | .stem u => f x u
  | .fork u v => f (f y u) v

/-- A fork whose left part has shape `s`, with right part `y`, applied to `z`. -/
def evalF (f : U → U → U) : Shape U → U → U → U
  | .bot, _, _ => c .bot
  | .leaf, y, _ => y
  | .stem x, y, z => f (f x z) (f y z)
  | .fork w x, y, z => evalT c f w x y (d z)

/-- An element of shape `s` applied to `z`. -/
def evalS (f : U → U → U) : Shape U → U → U
  | .bot, _ => c .bot
  | .leaf, z => c (.stem z)
  | .stem u, z => c (.fork u z)
  | .fork p y, z => evalF c d f (d p) y z

/-- The evaluator functional `Φ`: one unfolding of the evaluator equations,
with `f` for the recursive calls. -/
def step (f : U → U → U) (a z : U) : U := evalS c d f (d a) z

/-- The Kleene approximants: `app₀ = const (c ⊥)`, `appₙ₊₁ = Φ appₙ`. -/
def approx : Nat → U → U → U
  | 0 => fun _ _ => c .bot
  | n + 1 => step c d (approx n)

/-- The finite partial trees, read in `U` through `c`. -/
def emb : PT → U
  | .bot => c .bot
  | .leaf => c .leaf
  | .stem p => c (.stem (emb p))
  | .fork p q => c (.fork (emb p) (emb q))

/-- **On finite elements the approximants are the approximate applications of
the lazy-tree model.** Only `d ∘ c = id` is used. -/
theorem approx_emb (dc : ∀ s, d (c s) = s) :
    ∀ (n : Nat) (p q : PT), approx c d n (emb c p) (emb c q) = emb c (PT.papp n p q) := by
  intro n
  induction n with
  | zero => intro p q; rfl
  | succ n ih =>
    intro p q
    cases p with
    | bot => simp only [approx, step, emb, dc, evalS, PT.papp]
    | leaf => simp only [approx, step, emb, dc, evalS, PT.papp]
    | stem p => simp only [approx, step, emb, dc, evalS, PT.papp]
    | fork p y =>
      cases p with
      | bot => simp only [approx, step, emb, dc, evalS, evalF, PT.papp]
      | leaf => simp only [approx, step, emb, dc, evalS, evalF, PT.papp]
      | stem x => simp only [approx, step, emb, dc, evalS, evalF, PT.papp, ih]
      | fork w x =>
        cases q with
        | bot => simp only [approx, step, emb, dc, evalS, evalF, evalT, PT.papp]
        | leaf => simp only [approx, step, emb, dc, evalS, evalF, evalT, PT.papp]
        | stem u => simp only [approx, step, emb, dc, evalS, evalF, evalT, PT.papp, ih]
        | fork u v => simp only [approx, step, emb, dc, evalS, evalF, evalT, PT.papp, ih]

end Kleene

/-! ## Continuous tree-reflexive objects and monotonicity of the approximants -/

/-- A two-argument map that is monotone in both arguments and preserves
suprema of increasing sequences, taken jointly. -/
structure OmegaCPO.Cont2 {U : Type u} (O : OmegaCPO U) (f : U → U → U) : Prop where
  mono : ∀ {a a' z z' : U}, O.le a a' → O.le z z' → O.le (f a z) (f a' z')
  cont : ∀ {x y : Nat → U}, O.Chain x → O.Chain y →
    O.le (f (O.sup x) (O.sup y)) (O.sup fun k => f (x k) (y k))

namespace OmegaCPO.Cont2
variable {U : Type u} {O : OmegaCPO U} {f : U → U → U}

theorem chain (hf : O.Cont2 f) {x y : Nat → U} (hx : O.Chain x) (hy : O.Chain y) :
    O.Chain (fun k => f (x k) (y k)) :=
  fun k => hf.mono (hx k) (hy k)

theorem le_sup2 (hf : O.Cont2 f) {x y : Nat → U} (hx : O.Chain x) (hy : O.Chain y) {A B : U}
    (hA : O.le A (O.sup x)) (hB : O.le B (O.sup y)) :
    O.le (f A B) (O.sup fun k => f (x k) (y k)) :=
  O.le_trans (hf.mono hA hB) (hf.cont hx hy)

end OmegaCPO.Cont2

namespace TreeReflexive
variable {U : Type u}

/-- **Continuity of a tree-reflexive object** for an ω-cpo on its carrier:
`c ⊥` is the least element, and `c` and `d` are monotone and preserve least
upper bounds of increasing sequences, for the evident order on `Shape U`.
(With monotonicity, `c_cont` says `c S = ⨆ c (s k)` when `S` is the least upper
bound of the increasing sequence `s`, and `d_cont` says `d (⨆ x)` is the least
upper bound of the `d (x k)`.) These conditions involve `c` and `d` only, not
application. -/
structure Cont (R : TreeReflexive U) (O : OmegaCPO U) : Prop where
  bot_le : ∀ x, O.le (R.c .bot) x
  c_mono : ∀ {s s' : Shape U}, Shape.Le O.le s s' → O.le (R.c s) (R.c s')
  d_mono : ∀ {x y : U}, O.le x y → Shape.Le O.le (R.d x) (R.d y)
  c_cont : ∀ (s : Nat → Shape U) (S : Shape U), (∀ k, Shape.Le O.le (s k) (s (k + 1))) →
    (∀ k, Shape.Le O.le (s k) S) → (∀ S', (∀ k, Shape.Le O.le (s k) S') → Shape.Le O.le S S') →
    O.le (R.c S) (O.sup fun k => R.c (s k))
  d_cont : ∀ (x : Nat → U), O.Chain x → ∀ S : Shape U, (∀ k, Shape.Le O.le (R.d (x k)) S) →
    Shape.Le O.le (R.d (O.sup x)) S

/-- The Kleene approximants of a tree-reflexive object's evaluator. They depend
on `c` and `d` only. -/
def approx (R : TreeReflexive U) : Nat → U → U → U := Kleene.approx R.c R.d

/-- Application is a fixed point of the evaluator functional. -/
theorem app_step (R : TreeReflexive U) (a z : U) :
    R.app a z = Kleene.step R.c R.d R.app a z := by
  rw [R.app_eq]
  unfold Kleene.step
  generalize R.d a = sa
  cases sa with
  | bot => rfl
  | leaf => rfl
  | stem u => rfl
  | fork p y =>
    show _ = Kleene.evalF R.c R.d R.app (R.d p) y z
    dsimp only
    generalize R.d p = sp
    cases sp with
    | bot => rfl
    | leaf => rfl
    | stem x => rfl
    | fork w x =>
      show _ = Kleene.evalT R.c R.app w x y (R.d z)
      dsimp only
      generalize R.d z = sz
      cases sz <;> rfl

/-- `Φ` is monotone, in the form needed for the induction: if `f` is monotone
and below `g`, then `Φ f` is below `Φ g`. -/
theorem step_le_step {R : TreeReflexive U} {O : OmegaCPO U} {f g : U → U → U}
    (hf : ∀ {a a' z z' : U}, O.le a a' → O.le z z' → O.le (f a z) (f a' z'))
    (hfg : ∀ a z, O.le (f a z) (g a z)) (a z : U) :
    O.le (Kleene.step R.c R.d f a z) (Kleene.step R.c R.d g a z) := by
  unfold Kleene.step
  rcases R.d a with _ | _ | u | ⟨p, y⟩
  · exact O.le_refl _
  · exact O.le_refl _
  · exact O.le_refl _
  show O.le (Kleene.evalF R.c R.d f (R.d p) y z) (Kleene.evalF R.c R.d g (R.d p) y z)
  rcases R.d p with _ | _ | x | ⟨w, x⟩
  · exact O.le_refl _
  · exact O.le_refl _
  · exact O.le_trans (hf (hfg x z) (hfg y z)) (hfg _ _)
  show O.le (Kleene.evalT R.c f w x y (R.d z)) (Kleene.evalT R.c g w x y (R.d z))
  rcases R.d z with _ | _ | u | ⟨u, v⟩
  · exact O.le_refl _
  · exact O.le_refl _
  · exact hfg x u
  · exact O.le_trans (hf (hfg y u) (O.le_refl v)) (hfg _ _)

namespace Cont
section
variable {R : TreeReflexive U} {O : OmegaCPO U} (hR : R.Cont O)
include hR

theorem evalT_mono {f : U → U → U}
    (hf : ∀ {a a' z z' : U}, O.le a a' → O.le z z' → O.le (f a z) (f a' z'))
    {w w' x x' y y' : U} {s s' : Shape U} (hw : O.le w w') (hx : O.le x x') (hy : O.le y y')
    (hs : Shape.Le O.le s s') :
    O.le (Kleene.evalT R.c f w x y s) (Kleene.evalT R.c f w' x' y' s') := by
  cases hs with
  | bot => exact hR.bot_le _
  | leaf => exact hw
  | stem hu => exact hf hx hu
  | fork hu hv => exact hf (hf hy hu) hv

theorem evalF_mono {f : U → U → U}
    (hf : ∀ {a a' z z' : U}, O.le a a' → O.le z z' → O.le (f a z) (f a' z'))
    {y y' z z' : U} {s s' : Shape U} (hs : Shape.Le O.le s s') (hy : O.le y y') (hz : O.le z z') :
    O.le (Kleene.evalF R.c R.d f s y z) (Kleene.evalF R.c R.d f s' y' z') := by
  cases hs with
  | bot => exact hR.bot_le _
  | leaf => exact hy
  | stem hx => exact hf (hf hx hz) (hf hy hz)
  | fork hw hx => exact hR.evalT_mono hf hw hx hy (hR.d_mono hz)

theorem evalS_mono {f : U → U → U}
    (hf : ∀ {a a' z z' : U}, O.le a a' → O.le z z' → O.le (f a z) (f a' z'))
    {z z' : U} {s s' : Shape U} (hs : Shape.Le O.le s s') (hz : O.le z z') :
    O.le (Kleene.evalS R.c R.d f s z) (Kleene.evalS R.c R.d f s' z') := by
  cases hs with
  | bot => exact hR.bot_le _
  | leaf => exact hR.c_mono (.stem hz)
  | stem hu => exact hR.c_mono (.fork hu hz)
  | fork hp hy => exact hR.evalF_mono hf (hR.d_mono hp) hy hz

theorem step_mono {f : U → U → U}
    (hf : ∀ {a a' z z' : U}, O.le a a' → O.le z z' → O.le (f a z) (f a' z'))
    {a a' z z' : U} (ha : O.le a a') (hz : O.le z z') :
    O.le (Kleene.step R.c R.d f a z) (Kleene.step R.c R.d f a' z') :=
  hR.evalS_mono hf (hR.d_mono ha) hz

/-- The approximants are monotone in both arguments. -/
theorem approx_mono : ∀ (n : Nat) {a a' z z' : U}, O.le a a' → O.le z z' →
    O.le (R.approx n a z) (R.approx n a' z')
  | 0, _, _, _, _, _, _ => O.le_refl _
  | n + 1, _, _, _, _, ha, hz => hR.step_mono (approx_mono n) ha hz


/-- **Every fixed point of `Φ` is above every approximant.** -/
theorem approx_le_fix {g : U → U → U} (hg : ∀ a z, g a z = Kleene.step R.c R.d g a z) :
    ∀ (n : Nat) (a z : U), O.le (R.approx n a z) (g a z)
  | 0, _, _ => hR.bot_le _
  | n + 1, a, z => by
    rw [hg]
    exact step_le_step (hR.approx_mono n) (approx_le_fix hg n) a z

theorem approx_succ : ∀ (n : Nat) (a z : U), O.le (R.approx n a z) (R.approx (n + 1) a z)
  | 0, _, _ => hR.bot_le _
  | n + 1, a, z => step_le_step (hR.approx_mono n) (approx_succ n) a z

theorem approx_chain (a z : U) : O.Chain (fun n => R.approx n a z) :=
  fun n => hR.approx_succ n a z

theorem approx_le_approx {n m : Nat} (h : n ≤ m) {a a' z z' : U} (ha : O.le a a')
    (hz : O.le z z') : O.le (R.approx n a z) (R.approx m a' z') :=
  O.le_trans ((hR.approx_chain a z).mono h) (hR.approx_mono m ha hz)

/-- In particular every approximant is below application. -/
theorem approx_le_app (n : Nat) (a z : U) : O.le (R.approx n a z) (R.app a z) :=
  hR.approx_le_fix R.app_step n a z

/-! ### Continuity of the approximants -/

theorem fst_mono {s s' : Shape U} (h : Shape.Le O.le s s') :
    O.le (Shape.fst (R.c .bot) s) (Shape.fst (R.c .bot) s') := by
  cases h with
  | bot => exact hR.bot_le _
  | leaf => exact O.le_refl _
  | stem h => exact h
  | fork h _ => exact h

theorem snd_mono {s s' : Shape U} (h : Shape.Le O.le s s') :
    O.le (Shape.snd (R.c .bot) s) (Shape.snd (R.c .bot) s') := by
  cases h with
  | bot => exact hR.bot_le _
  | leaf => exact O.le_refl _
  | stem _ => exact O.le_refl _
  | fork _ h => exact h

theorem fst_chain {x : Nat → U} (hx : O.Chain x) :
    O.Chain (fun k => Shape.fst (R.c .bot) (R.d (x k))) :=
  fun k => hR.fst_mono (hR.d_mono (hx k))

theorem snd_chain {x : Nat → U} (hx : O.Chain x) :
    O.Chain (fun k => Shape.snd (R.c .bot) (R.d (x k))) :=
  fun k => hR.snd_mono (hR.d_mono (hx k))

theorem d_le_sup {x : Nat → U} (hx : O.Chain x) (k : Nat) :
    Shape.Le O.le (R.d (x k)) (R.d (O.sup x)) :=
  hR.d_mono (O.le_sup hx k)

/-- If the supremum of an increasing sequence has a shape other than `⊥`, some
member of the sequence does. -/
theorem exists_ne_bot {x : Nat → U} (hx : O.Chain x) (h : R.d (O.sup x) ≠ .bot) :
    ∃ K, R.d (x K) ≠ .bot := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply Shape.Le.bot_right
  apply hR.d_cont x hx
  intro k
  have e : R.d (x k) = .bot := Classical.byContradiction fun h' => hn ⟨k, h'⟩
  rw [e]
  exact .bot _

/-- If the supremum is a leaf, the sequence is eventually a leaf. -/
theorem ev_leaf {x : Nat → U} (hx : O.Chain x) (h : R.d (O.sup x) = .leaf) :
    ∃ K, ∀ k, K ≤ k → R.d (x k) = .leaf := by
  obtain ⟨K, hK⟩ := hR.exists_ne_bot hx (by rw [h]; nofun)
  refine ⟨K, fun k hk => ?_⟩
  have h1 := hR.d_mono (hx.mono hk)
  have h2 := hR.d_le_sup hx k
  rw [h] at h2
  generalize R.d (x K) = s0 at hK h1
  generalize R.d (x k) = s at h1 h2 ⊢
  cases h2 with
  | bot => exact absurd (Shape.Le.bot_right h1) hK
  | leaf => rfl

/-- If the supremum is a stem, the sequence is eventually a stem, and the
supremum's component is the supremum of the components. -/
theorem ev_stem {x : Nat → U} (hx : O.Chain x) {u : U} (h : R.d (O.sup x) = .stem u) :
    (∃ K, ∀ k, K ≤ k → R.d (x k) = .stem (Shape.fst (R.c .bot) (R.d (x k)))) ∧
      u = O.sup (fun k => Shape.fst (R.c .bot) (R.d (x k))) := by
  obtain ⟨K, hK⟩ := hR.exists_ne_bot hx (by rw [h]; nofun)
  have hev : ∀ k, K ≤ k → R.d (x k) = .stem (Shape.fst (R.c .bot) (R.d (x k))) := by
    intro k hk
    have h1 := hR.d_mono (hx.mono hk)
    have h2 := hR.d_le_sup hx k
    rw [h] at h2
    generalize R.d (x K) = s0 at hK h1
    generalize R.d (x k) = s at h1 h2 ⊢
    cases h2 with
    | bot => exact absurd (Shape.Le.bot_right h1) hK
    | stem _ => rfl
  refine ⟨⟨K, hev⟩, O.le_antisymm ?_ ?_⟩
  · have hub : ∀ k, Shape.Le O.le (R.d (x k))
        (.stem (O.sup (fun k => Shape.fst (R.c .bot) (R.d (x k))))) := by
      intro k
      refine Shape.Le.trans O (hR.d_mono (hx.mono (Nat.le_add_right k K))) ?_
      rw [hev (k + K) (Nat.le_add_left K k)]
      exact .stem (O.le_sup (hR.fst_chain hx) (k + K))
    have e := hR.d_cont x hx _ hub
    rw [h] at e
    cases e with | stem h' => exact h'
  · apply O.sup_le (hR.fst_chain hx)
    intro k
    have e := hR.fst_mono (hR.d_le_sup hx k)
    rw [h] at e
    exact e

/-- If the supremum is a fork, the sequence is eventually a fork, and the
supremum's components are the suprema of the components. -/
theorem ev_fork {x : Nat → U} (hx : O.Chain x) {u v : U} (h : R.d (O.sup x) = .fork u v) :
    (∃ K, ∀ k, K ≤ k → R.d (x k) =
        .fork (Shape.fst (R.c .bot) (R.d (x k))) (Shape.snd (R.c .bot) (R.d (x k)))) ∧
      u = O.sup (fun k => Shape.fst (R.c .bot) (R.d (x k))) ∧
      v = O.sup (fun k => Shape.snd (R.c .bot) (R.d (x k))) := by
  obtain ⟨K, hK⟩ := hR.exists_ne_bot hx (by rw [h]; nofun)
  have hev : ∀ k, K ≤ k → R.d (x k) =
      .fork (Shape.fst (R.c .bot) (R.d (x k))) (Shape.snd (R.c .bot) (R.d (x k))) := by
    intro k hk
    have h1 := hR.d_mono (hx.mono hk)
    have h2 := hR.d_le_sup hx k
    rw [h] at h2
    generalize R.d (x K) = s0 at hK h1
    generalize R.d (x k) = s at h1 h2 ⊢
    cases h2 with
    | bot => exact absurd (Shape.Le.bot_right h1) hK
    | fork _ _ => rfl
  have hub : ∀ k, Shape.Le O.le (R.d (x k))
      (.fork (O.sup (fun k => Shape.fst (R.c .bot) (R.d (x k))))
        (O.sup (fun k => Shape.snd (R.c .bot) (R.d (x k))))) := by
    intro k
    refine Shape.Le.trans O (hR.d_mono (hx.mono (Nat.le_add_right k K))) ?_
    rw [hev (k + K) (Nat.le_add_left K k)]
    exact .fork (O.le_sup (hR.fst_chain hx) (k + K)) (O.le_sup (hR.snd_chain hx) (k + K))
  have e := hR.d_cont x hx _ hub
  rw [h] at e
  cases e with
  | fork h1 h2 =>
    refine ⟨⟨K, hev⟩, O.le_antisymm h1 ?_, O.le_antisymm h2 ?_⟩
    · apply O.sup_le (hR.fst_chain hx)
      intro k
      have e := hR.fst_mono (hR.d_le_sup hx k)
      rw [h] at e
      exact e
    · apply O.sup_le (hR.snd_chain hx)
      intro k
      have e := hR.snd_mono (hR.d_le_sup hx k)
      rw [h] at e
      exact e

theorem c_stem_cont {z : Nat → U} (hz : O.Chain z) :
    O.le (R.c (.stem (O.sup z))) (O.sup fun k => R.c (.stem (z k))) := by
  apply hR.c_cont (fun k => .stem (z k)) _ (fun k => .stem (hz k))
    (fun k => .stem (O.le_sup hz k))
  intro S' hS'
  have h0 : Shape.Le O.le (.stem (z 0)) S' := hS' 0
  cases S' with
  | bot => cases h0
  | leaf => cases h0
  | fork _ _ => cases h0
  | stem u' =>
    refine .stem (O.sup_le hz fun k => ?_)
    have hk : Shape.Le O.le (.stem (z k)) (.stem u') := hS' k
    cases hk with | stem h => exact h

theorem c_fork_cont {u z : Nat → U} (hu : O.Chain u) (hz : O.Chain z) :
    O.le (R.c (.fork (O.sup u) (O.sup z))) (O.sup fun k => R.c (.fork (u k) (z k))) := by
  apply hR.c_cont (fun k => .fork (u k) (z k)) _ (fun k => .fork (hu k) (hz k))
    (fun k => .fork (O.le_sup hu k) (O.le_sup hz k))
  intro S' hS'
  have h0 : Shape.Le O.le (.fork (u 0) (z 0)) S' := hS' 0
  cases S' with
  | bot => cases h0
  | leaf => cases h0
  | stem _ => cases h0
  | fork u' z' =>
    refine .fork (O.sup_le hu fun k => ?_) (O.sup_le hz fun k => ?_)
    · have hk : Shape.Le O.le (.fork (u k) (z k)) (.fork u' z') := hS' k
      cases hk with | fork h _ => exact h
    · have hk : Shape.Le O.le (.fork (u k) (z k)) (.fork u' z') := hS' k
      cases hk with | fork _ h => exact h

/-- **`Φ` preserves continuity.** If `f` is monotone and continuous, so is
`Φ f`, jointly in both arguments. -/
theorem step_cont {f : U → U → U} (hf : O.Cont2 f) {a z : Nat → U} (ha : O.Chain a)
    (hz : O.Chain z) :
    O.le (Kleene.step R.c R.d f (O.sup a) (O.sup z))
      (O.sup fun k => Kleene.step R.c R.d f (a k) (z k)) := by
  have hM : O.Chain (fun k => Kleene.step R.c R.d f (a k) (z k)) :=
    fun k => hR.step_mono hf.mono (ha k) (hz k)
  have key : ∀ {X : U} {g : Nat → U}, O.Chain g → O.le X (O.sup g) → ∀ K : Nat,
      (∀ k, K ≤ k → g k = Kleene.step R.c R.d f (a k) (z k)) →
      O.le X (O.sup fun k => Kleene.step R.c R.d f (a k) (z k)) := by
    intro X g hg hX K hK
    exact O.le_trans hX (O.sup_le_sup_of_eventually hg hM K
      (fun k hk => by rw [hK k hk]; exact O.le_refl _))
  show O.le (Kleene.evalS R.c R.d f (R.d (O.sup a)) (O.sup z)) _
  cases hA : R.d (O.sup a) with
  | bot => exact hR.bot_le _
  | leaf =>
    obtain ⟨K, hK⟩ := hR.ev_leaf ha hA
    refine key (fun k => hR.c_mono (.stem (hz k))) (hR.c_stem_cont hz) K (fun k hk => ?_)
    show _ = Kleene.evalS R.c R.d f (R.d (a k)) (z k)
    rw [hK k hk]; rfl
  | stem u =>
    obtain ⟨⟨K, hK⟩, rfl⟩ := hR.ev_stem ha hA
    refine key (fun k => hR.c_mono (.fork (hR.fst_chain ha k) (hz k)))
      (hR.c_fork_cont (hR.fst_chain ha) hz) K (fun k hk => ?_)
    show _ = Kleene.evalS R.c R.d f (R.d (a k)) (z k)
    rw [hK k hk]; rfl
  | fork P Y =>
    obtain ⟨⟨K, hK⟩, rfl, rfl⟩ := hR.ev_fork ha hA
    have hp := hR.fst_chain ha
    have hy := hR.snd_chain ha
    show O.le (Kleene.evalF R.c R.d f
      (R.d (O.sup fun k => Shape.fst (R.c .bot) (R.d (a k))))
      (O.sup fun k => Shape.snd (R.c .bot) (R.d (a k))) (O.sup z)) _
    cases hP : R.d (O.sup fun k => Shape.fst (R.c .bot) (R.d (a k))) with
    | bot => exact hR.bot_le _
    | leaf =>
      obtain ⟨K1, hK1⟩ := hR.ev_leaf hp hP
      refine key hy (O.le_refl _) (K + K1) (fun k hk => ?_)
      show _ = Kleene.evalS R.c R.d f (R.d (a k)) (z k)
      rw [hK k (by omega)]
      show _ = Kleene.evalF R.c R.d f (R.d (Shape.fst (R.c .bot) (R.d (a k)))) _ (z k)
      rw [hK1 k (by omega)]; rfl
    | stem X =>
      obtain ⟨⟨K1, hK1⟩, rfl⟩ := hR.ev_stem hp hP
      have hx := hR.fst_chain hp
      refine key (hf.chain (hf.chain hx hz) (hf.chain hy hz))
        (hf.le_sup2 (hf.chain hx hz) (hf.chain hy hz) (hf.cont hx hz) (hf.cont hy hz))
        (K + K1) (fun k hk => ?_)
      show _ = Kleene.evalS R.c R.d f (R.d (a k)) (z k)
      rw [hK k (by omega)]
      show _ = Kleene.evalF R.c R.d f (R.d (Shape.fst (R.c .bot) (R.d (a k)))) _ (z k)
      rw [hK1 k (by omega)]; rfl
    | fork W X =>
      obtain ⟨⟨K1, hK1⟩, rfl, rfl⟩ := hR.ev_fork hp hP
      have hw := hR.fst_chain hp
      have hx := hR.snd_chain hp
      show O.le (Kleene.evalT R.c f _ _ _ (R.d (O.sup z))) _
      cases hZ : R.d (O.sup z) with
      | bot => exact hR.bot_le _
      | leaf =>
        obtain ⟨K2, hK2⟩ := hR.ev_leaf hz hZ
        refine key hw (O.le_refl _) (K + K1 + K2) (fun k hk => ?_)
        show _ = Kleene.evalS R.c R.d f (R.d (a k)) (z k)
        rw [hK k (by omega)]
        show _ = Kleene.evalF R.c R.d f (R.d (Shape.fst (R.c .bot) (R.d (a k)))) _ (z k)
        rw [hK1 k (by omega)]
        show _ = Kleene.evalT R.c f _ _ _ (R.d (z k))
        rw [hK2 k (by omega)]; rfl
      | stem V =>
        obtain ⟨⟨K2, hK2⟩, rfl⟩ := hR.ev_stem hz hZ
        have hu := hR.fst_chain hz
        refine key (hf.chain hx hu) (hf.cont hx hu) (K + K1 + K2) (fun k hk => ?_)
        show _ = Kleene.evalS R.c R.d f (R.d (a k)) (z k)
        rw [hK k (by omega)]
        show _ = Kleene.evalF R.c R.d f (R.d (Shape.fst (R.c .bot) (R.d (a k)))) _ (z k)
        rw [hK1 k (by omega)]
        show _ = Kleene.evalT R.c f _ _ _ (R.d (z k))
        rw [hK2 k (by omega)]; rfl
      | fork V1 V2 =>
        obtain ⟨⟨K2, hK2⟩, rfl, rfl⟩ := hR.ev_fork hz hZ
        have hu := hR.fst_chain hz
        have hv := hR.snd_chain hz
        refine key (hf.chain (hf.chain hy hu) hv)
          (hf.le_sup2 (hf.chain hy hu) hv (hf.cont hy hu) (O.le_refl _))
          (K + K1 + K2) (fun k hk => ?_)
        show _ = Kleene.evalS R.c R.d f (R.d (a k)) (z k)
        rw [hK k (by omega)]
        show _ = Kleene.evalF R.c R.d f (R.d (Shape.fst (R.c .bot) (R.d (a k)))) _ (z k)
        rw [hK1 k (by omega)]
        show _ = Kleene.evalT R.c f _ _ _ (R.d (z k))
        rw [hK2 k (by omega)]; rfl

/-- **The approximants are continuous.** -/
theorem approx_cont : ∀ n : Nat, O.Cont2 (R.approx n)
  | 0 => ⟨fun _ _ => O.le_refl _, fun _ _ => hR.bot_le _⟩
  | n + 1 => ⟨hR.step_mono (approx_cont n).mono, hR.step_cont (approx_cont n)⟩

/-- Suprema of approximants commute with suprema of the arguments. -/
theorem sup_approx_le {x y : Nat → U} (hx : O.Chain x) (hy : O.Chain y) :
    O.le (O.sup fun n => R.approx n (O.sup x) (O.sup y))
      (O.sup fun n => R.approx n (x n) (y n)) := by
  have hG : O.Chain (fun n => R.approx n (x n) (y n)) :=
    fun n => hR.approx_le_approx (Nat.le_succ n) (hx n) (hy n)
  apply O.sup_le (hR.approx_chain _ _)
  intro n
  refine O.le_trans ((hR.approx_cont n).cont hx hy) ?_
  apply O.sup_le_sup_of_eventually ((hR.approx_cont n).chain hx hy) hG n
  intro m hm
  exact hR.approx_le_approx hm (O.le_refl _) (O.le_refl _)

/-! ### Finite elements -/

theorem emb_mono {p q : PT} (h : PT.Le p q) : O.le (Kleene.emb R.c p) (Kleene.emb R.c q) := by
  induction h with
  | bot q => exact hR.bot_le _
  | leaf => exact O.le_refl _
  | stem _ ih => exact hR.c_mono (.stem ih)
  | fork _ _ ih1 ih2 => exact hR.c_mono (.fork ih1 ih2)

theorem sem_chain {α : Type v} (t : Tm α) : O.Chain (fun n => Kleene.emb R.c (Tm.sem n t)) :=
  fun n => hR.emb_mono (Tm.sem_mono (Nat.le_succ n) t)

end
end Cont

/-! ## Least tree-reflexive objects -/

/-- **A least tree-reflexive object** for an ω-cpo on its carrier: it is
continuous (`TreeReflexive.Cont`), and application is the supremum of the
Kleene approximants of the evaluator, that is, its least fixed point
(`TreeReflexive.IsLeast.app_le`). -/
structure IsLeast (R : TreeReflexive U) (O : OmegaCPO U) : Prop extends Cont R O where
  app_sup : ∀ a z, R.app a z = O.sup fun n => R.approx n a z

namespace IsLeast
variable {R : TreeReflexive U} {O : OmegaCPO U} (hR : R.IsLeast O)
include hR

/-- **Application is the least fixed point of the evaluator.** It is below the
application of every tree-reflexive structure with the same `c` and `d`. -/
theorem app_le (R' : TreeReflexive U) (hc : R'.c = R.c) (hd : R'.d = R.d) (a z : U) :
    O.le (R.app a z) (R'.app a z) := by
  rw [hR.app_sup]
  apply O.sup_le (hR.toCont.approx_chain a z)
  intro n
  apply hR.toCont.approx_le_fix (g := R'.app) _ n a z
  intro a z
  have e := R'.app_step a z
  rw [hc, hd] at e
  exact e

/-- Application is therefore determined by `c`, `d` and the order. -/
theorem app_unique {R' : TreeReflexive U} (hR' : R'.IsLeast O) (hc : R'.c = R.c)
    (hd : R'.d = R.d) : R'.app = R.app :=
  funext fun a => funext fun z =>
    O.le_antisymm (hR'.app_le R hc.symm hd.symm a z) (hR.app_le R' hc hd a z)

/-- **The denotation of a term is the supremum of its finite approximants**,
read in `U`; variables are read as `c ⊥`. -/
theorem interp_eq_sup {α : Type v} : ∀ t : Tm α,
    Tm.interp (A := R.Carrier) (fun _ => R.cC .bot) t =
      O.sup fun n => Kleene.emb R.c (Tm.sem n t)
  | .L => (O.sup_const (R.c .leaf)).symm
  | .V _ => (O.sup_const (R.c .bot)).symm
  | .A f a => by
    have ihf := interp_eq_sup f
    have iha := interp_eq_sup a
    have hF := hR.toCont.sem_chain f
    have hA := hR.toCont.sem_chain a
    show R.app (Tm.interp (A := R.Carrier) _ f) (Tm.interp (A := R.Carrier) _ a) = _
    rw [ihf, iha, hR.app_sup]
    have e : (fun n => Kleene.emb R.c (Tm.sem n (Tm.A f a))) = fun n =>
        R.approx n (Kleene.emb R.c (Tm.sem n f)) (Kleene.emb R.c (Tm.sem n a)) :=
      funext fun n => (Kleene.approx_emb R.c R.d R.dc n _ _).symm
    rw [e]
    have hG : O.Chain (fun n =>
        R.approx n (Kleene.emb R.c (Tm.sem n f)) (Kleene.emb R.c (Tm.sem n a))) :=
      fun n => hR.toCont.approx_le_approx (Nat.le_succ n) (hF n) (hA n)
    apply O.le_antisymm
    · exact hR.toCont.sup_approx_le hF hA
    · apply O.sup_le hG
      intro m
      exact O.le_sup_of_le (hR.toCont.approx_chain _ _) m
        (hR.toCont.approx_mono m (O.le_sup hF m) (O.le_sup hA m))

/-- **Adequacy at `⊥`.** A term without a head normal form denotes `c ⊥`. -/
theorem interp_not_hnf {α : Type v} {t : Tm α} (h : ¬ Tm.HNF t) :
    Tm.interp (A := R.Carrier) (fun _ => R.cC .bot) t = R.cC .bot := by
  rw [hR.interp_eq_sup]
  have e : ∀ n, Tm.sem n t = .bot := fun n =>
    Classical.byContradiction fun hn => h ((Tm.sem_ne_bot_iff t).mp ⟨n, hn⟩)
  simp only [e]
  exact O.sup_const _

/-- Terms with the same lazy normal form have the same denotation. -/
theorem interp_eq_of_bteq {α : Type v} {t s : Tm α} (h : Tm.BTeq t s) :
    Tm.interp (A := R.Carrier) (fun _ => R.cC .bot) t =
      Tm.interp (A := R.Carrier) (fun _ => R.cC .bot) s := by
  rw [hR.interp_eq_sup, hR.interp_eq_sup]
  have key : ∀ {t s : Tm α}, Tm.BTeq t s →
      O.le (O.sup fun n => Kleene.emb R.c (Tm.sem n t))
        (O.sup fun n => Kleene.emb R.c (Tm.sem n s)) := by
    intro t s h
    apply O.sup_le (hR.toCont.sem_chain t)
    intro n
    obtain ⟨m, hm⟩ := Tm.sem_complete ((h _).mp (Tm.sem_approx n t))
    exact O.le_sup_of_le (hR.toCont.sem_chain s) m (hR.toCont.emb_mono hm)
  exact O.le_antisymm (key h) (key fun d => (h d).symm)

end IsLeast

/-! ### Kleene's theorem: the least fixed point exists -/

/-- The supremum of the approximants. -/
def kleeneApp (R : TreeReflexive U) (O : OmegaCPO U) (a z : U) : U :=
  O.sup fun n => R.approx n a z

theorem OmegaCPO.sup_succ {O : OmegaCPO U} {x : Nat → U} (hx : O.Chain x) :
    O.sup (fun n => x (n + 1)) = O.sup x := by
  have hx' : O.Chain (fun n => x (n + 1)) := fun n => hx (n + 1)
  exact O.le_antisymm (O.sup_le hx' fun n => O.le_sup hx (n + 1))
    (O.sup_le hx fun n => O.le_trans (hx n) (O.le_sup hx' n))

namespace Cont
variable {R : TreeReflexive U} {O : OmegaCPO U} (hR : R.Cont O)
include hR

/-- **Kleene's theorem.** In a continuous tree-reflexive object, the supremum
of the approximants is a fixed point of `Φ`. -/
theorem kleene_step (a z : U) :
    R.kleeneApp O a z = Kleene.step R.c R.d (R.kleeneApp O) a z := by
  unfold kleeneApp
  rw [← OmegaCPO.sup_succ (hR.approx_chain a z)]
  apply O.le_antisymm
  · apply O.sup_le (fun n => hR.approx_chain a z (n + 1))
    intro n
    exact step_le_step (hR.approx_mono n) (fun a z => O.le_sup (hR.approx_chain a z) n) a z
  · have hc : O.Chain (fun n => Kleene.step R.c R.d (R.approx n) a z) :=
      fun n => hR.approx_chain a z (n + 1)
    show O.le _ (O.sup fun n => Kleene.step R.c R.d (R.approx n) a z)
    unfold Kleene.step at hc ⊢
    generalize R.d a = sa at hc ⊢
    cases sa with
    | bot => exact hR.bot_le _
    | leaf => exact O.le_sup hc 0
    | stem u => exact O.le_sup hc 0
    | fork p y =>
      simp only [Kleene.evalS] at hc ⊢
      generalize R.d p = sp at hc ⊢
      cases sp with
      | bot => exact hR.bot_le _
      | leaf => exact O.le_sup hc 0
      | stem x => exact hR.sup_approx_le (hR.approx_chain x z) (hR.approx_chain y z)
      | fork w x =>
        simp only [Kleene.evalF] at hc ⊢
        generalize R.d z = sz at hc ⊢
        cases sz with
        | bot => exact hR.bot_le _
        | leaf => exact O.le_sup hc 0
        | stem u => exact O.le_refl _
        | fork u v =>
          have e := hR.sup_approx_le (hR.approx_chain y u) (O.chain_const v)
          rw [O.sup_const v] at e
          exact e

/-- The least tree-reflexive structure with the structure maps of `R`. -/
def leastReflexive : TreeReflexive U where
  c := R.c
  d := R.d
  dc := R.dc
  app := R.kleeneApp O
  app_eq := by
    intro a z
    rw [hR.kleene_step]
    unfold Kleene.step
    generalize R.d a = sa
    cases sa with
    | bot => rfl
    | leaf => rfl
    | stem u => rfl
    | fork p y =>
      show Kleene.evalF R.c R.d _ (R.d p) y z = _
      dsimp only
      generalize R.d p = sp
      cases sp with
      | bot => rfl
      | leaf => rfl
      | stem x => rfl
      | fork w x =>
        show Kleene.evalT R.c _ w x y (R.d z) = _
        dsimp only
        generalize R.d z = sz
        cases sz <;> rfl

/-- **Every continuous pair `c`, `d` carries a least tree-reflexive
structure.** -/
theorem leastReflexive_isLeast : hR.leastReflexive.IsLeast O where
  toCont := ⟨hR.bot_le, hR.c_mono, hR.d_mono, hR.c_cont, hR.d_cont⟩
  app_sup _ _ := rfl

/-- **Leastness is being the least fixed point.** A continuous tree-reflexive
object is least exactly when its application is below that of every
tree-reflexive structure with the same `c` and `d`. -/
theorem isLeast_iff : R.IsLeast O ↔
    ∀ R' : TreeReflexive U, R'.c = R.c → R'.d = R.d → ∀ a z, O.le (R.app a z) (R'.app a z) := by
  constructor
  · intro h R' hc hd a z
    exact h.app_le R' hc hd a z
  · intro h
    refine ⟨hR, fun a z => O.le_antisymm (h hR.leastReflexive rfl rfl a z) ?_⟩
    exact O.sup_le (hR.approx_chain a z) (fun n => hR.approx_le_app n a z)

end Cont

end TreeReflexive

/-! ## The theories of least tree-reflexive objects -/

namespace Tm
open TreeAlgebra
variable {U : Type u} {α : Type v}

/-- The theory of a tree-reflexive object at the assignment that reads every
variable as `c ⊥`. -/
def botTheory (R : TreeReflexive U) (α : Type v) : Theory α where
  rel t s := interp (A := R.Carrier) (fun _ => R.cC .bot) t =
    interp (A := R.Carrier) (fun _ => R.cC .bot) s
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2
  app h1 h2 := by
    show interp _ _ ⬝ interp _ _ = interp _ _ ⬝ interp _ _
    rw [h1, h2]
  conv h := h.interp_eq _

/-- **In a least tree-reflexive object, terms denote the same element exactly
when they have the same lazy normal form** (variables read as `c ⊥`). The
forward direction is sensibility (`TreeReflexive.IsLeast.interp_not_hnf`)
followed by `Tm.sensible_le_bt`. -/
theorem least_interp_iff {R : TreeReflexive U} {O : OmegaCPO U} (hR : R.IsLeast O)
    (t s : Tm α) :
    interp (A := R.Carrier) (fun _ => R.cC .bot) t =
      interp (A := R.Carrier) (fun _ => R.cC .bot) s ↔ BTeq t s := by
  constructor
  · intro h
    refine sensible_le_bt (botTheory R α) (fun t s ht hs => ?_) ⟨L, L ∙ L, ?_⟩ h
    · show interp _ t = interp _ s
      rw [hR.interp_not_hnf ht, hR.interp_not_hnf hs]
    · intro e
      have e' : R.cC .leaf = R.cC (.stem (R.cC .leaf)) := e.trans (R.stem_eq _)
      cases R.cC_injective e'
  · exact hR.interp_eq_of_bteq

section
variable {R : TreeReflexive U} {O : OmegaCPO U} (hR : R.IsLeast O)
include hR

/-- **Sensibility.** In a least tree-reflexive object every closed term
without a head normal form denotes `c ⊥`. -/
theorem least_not_hnf {t : Tm Empty} (h : ¬ HNF t) (ρ : Empty → R.Carrier) :
    interp ρ t = R.cC .bot := by
  rw [show ρ = (fun _ => R.cC .bot) from funext nofun]
  exact hR.interp_not_hnf h

/-- **The closed theory of a least tree-reflexive object is sensible.** -/
theorem least_sensible {t s : Tm Empty} (ht : ¬ HNF t) (hs : ¬ HNF s) :
    Holds R.Carrier t s :=
  fun ρ => (least_not_hnf hR ht ρ).trans (least_not_hnf hR hs ρ).symm

/-- Hence, by `Tm.sensible_le_bt`, it is contained in lazy-tree equality. -/
theorem least_le_bt {t s : Tm Empty} (h : Holds R.Carrier t s) : BTeq t s :=
  sensible_le_bt (thy R.Carrier) (fun _ _ => least_sensible hR) ⟨L, L ∙ L, tr_consistent R⟩ h

/-- **The closed theory of a least tree-reflexive object is exactly lazy-tree
equality.** No bijectivity of `c` is needed. -/
theorem least_closed_iff (t s : Tm Empty) : Holds R.Carrier t s ↔ BTeq t s := by
  constructor
  · exact least_le_bt hR
  · intro h ρ
    rw [show ρ = (fun _ => R.cC .bot) from funext nofun]
    exact hR.interp_eq_of_bteq h

/-- All least tree-reflexive objects have the closed theory of the lazy trees. -/
theorem least_closed_lazy (t s : Tm Empty) :
    Holds R.Carrier t s ↔ Holds Lazy.treeReflexive.Carrier t s :=
  (least_closed_iff hR t s).trans (bt_closed_lazy t s)

end

end Tm

/-! ## The lazy trees are least; the non-least structure is not -/

namespace TreeReflexive

/-- A tree-reflexive object whose structure map `c` is surjective and an order
embedding (`c s ≤ c s'` exactly when `s ≤ s'`) is continuous. -/
theorem cont_of_iso {U : Type u} (R : TreeReflexive U) (O : OmegaCPO U)
    (hs : Function.Surjective R.c)
    (hle : ∀ s s', O.le (R.c s) (R.c s') ↔ Shape.Le O.le s s') : R.Cont O := by
  have cd : ∀ x, R.c (R.d x) = x := fun x => by obtain ⟨s, rfl⟩ := hs x; rw [R.dc]
  refine ⟨fun x => ?_, fun h => (hle _ _).mpr h, fun h => (hle _ _).mp (by rw [cd, cd]; exact h),
    ?_, ?_⟩
  · rw [← cd x]; exact (hle _ _).mpr (.bot _)
  · intro s S hs' _ hlub
    have hc : O.Chain (fun k => R.c (s k)) := fun k => (hle _ _).mpr (hs' k)
    rw [← cd (O.sup fun k => R.c (s k))]
    apply (hle _ _).mpr
    apply hlub
    intro k
    apply (hle _ _).mp
    rw [cd]
    exact O.le_sup hc k
  · intro x hx S hS
    apply (hle _ _).mp
    rw [cd]
    apply O.sup_le hx
    intro k
    rw [← cd (x k)]
    exact (hle _ _).mpr (hS k)

end TreeReflexive

namespace Lazy
open PT

/-- Inclusion of lazy trees. -/
def Incl (I J : Lazy) : Prop := ∀ e, I.mem e → J.mem e

theorem incl_chain {x : Nat → Lazy} (hx : ∀ k, Incl (x k) (x (k + 1))) {i j : Nat}
    (h : i ≤ j) : Incl (x i) (x j) := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun e h => hx _ e (ih e h)

/-- The union of an increasing sequence of lazy trees. -/
def union (x : Nat → Lazy) (hx : ∀ k, Incl (x k) (x (k + 1))) : Lazy where
  mem e := ∃ k, (x k).mem e
  ideal := {
    bot := ⟨0, (x 0).ideal.bot⟩
    down := fun hle ⟨k, hk⟩ => ⟨k, (x k).ideal.down hle hk⟩
    dir := by
      rintro e e' ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨f, hf, h1, h2⟩ := (x (i + j)).ideal.dir
        (incl_chain hx (Nat.le_add_right i j) e hi) (incl_chain hx (Nat.le_add_left j i) e' hj)
      exact ⟨f, ⟨i + j, hf⟩, h1, h2⟩ }

/-- The supremum: the union on increasing sequences, `⊥` otherwise. -/
noncomputable def supL (x : Nat → Lazy) : Lazy := by
  classical
  exact if hx : ∀ k, Incl (x k) (x (k + 1)) then union x hx else bot

theorem supL_eq {x : Nat → Lazy} (hx : ∀ k, Incl (x k) (x (k + 1))) : supL x = union x hx := by
  unfold supL
  split
  · rfl
  · contradiction

/-- **Lazy trees under inclusion form an ω-cpo**, with unions as suprema. -/
noncomputable def cpo : OmegaCPO Lazy where
  le := Incl
  le_refl _ _ h := h
  le_trans h1 h2 e h := h2 e (h1 e h)
  le_antisymm h1 h2 := ext fun e => ⟨h1 e, h2 e⟩
  sup := supL
  le_sup := by
    intro x hx k e h
    rw [supL_eq hx]
    exact ⟨k, h⟩
  sup_le := by
    intro x y hx h e he
    rw [supL_eq hx] at he
    obtain ⟨k, hk⟩ := he
    exact h k e hk

/-- The structure map is an order embedding. -/
theorem c_incl_iff (s s' : Shape Lazy) : Incl (c s) (c s') ↔ Shape.Le Incl s s' := by
  constructor
  · intro h
    cases s with
    | bot => exact .bot _
    | leaf =>
      have h1 := h .leaf trivial
      cases s' with
      | bot => exact False.elim h1
      | leaf => exact .leaf
      | stem _ => exact False.elim h1
      | fork _ _ => exact False.elim h1
    | stem u =>
      have h1 := h (.stem .bot) u.ideal.bot
      cases s' with
      | bot => exact False.elim h1
      | leaf => exact False.elim h1
      | stem u' => exact .stem fun e he => h (.stem e) he
      | fork _ _ => exact False.elim h1
    | fork u v =>
      have h1 := h (.fork .bot .bot) ⟨u.ideal.bot, v.ideal.bot⟩
      cases s' with
      | bot => exact False.elim h1
      | leaf => exact False.elim h1
      | stem _ => exact False.elim h1
      | fork u' v' =>
        exact .fork (fun e he => (h (.fork e .bot) ⟨he, v.ideal.bot⟩).1)
          (fun e he => (h (.fork .bot e) ⟨u.ideal.bot, he⟩).2)
  · intro h
    cases h with
    | bot s' =>
      intro e he
      cases e with
      | bot => exact (c s').ideal.bot
      | leaf => exact False.elim he
      | stem _ => exact False.elim he
      | fork _ _ => exact False.elim he
    | leaf => exact fun _ h => h
    | stem hu =>
      intro e he
      cases e with
      | bot => trivial
      | leaf => exact False.elim he
      | stem a => exact hu a he
      | fork _ _ => exact False.elim he
    | fork hu hv =>
      intro e he
      cases e with
      | bot => trivial
      | leaf => exact False.elim he
      | stem _ => exact False.elim he
      | fork a b => exact ⟨hu a he.1, hv b he.2⟩

/-- A finite partial tree, read as a lazy tree, is its principal ideal. -/
theorem mem_emb : ∀ (p e : PT), (Kleene.emb c p).mem e ↔ PT.Le e p
  | .bot, e => by
    constructor
    · intro h
      cases e with
      | bot => exact .bot _
      | leaf => exact False.elim h
      | stem _ => exact False.elim h
      | fork _ _ => exact False.elim h
    · intro h; rw [PT.Le.bot_right h]; trivial
  | .leaf, e => by
    constructor
    · intro h
      cases e with
      | bot => exact .bot _
      | leaf => exact .leaf
      | stem _ => exact False.elim h
      | fork _ _ => exact False.elim h
    · intro h; cases h <;> trivial
  | .stem p, e => by
    constructor
    · intro h
      cases e with
      | bot => exact .bot _
      | leaf => exact False.elim h
      | stem a => exact .stem ((mem_emb p a).mp h)
      | fork _ _ => exact False.elim h
    · intro h
      cases h with
      | bot => trivial
      | stem h => exact (mem_emb p _).mpr h
  | .fork p q, e => by
    constructor
    · intro h
      cases e with
      | bot => exact .bot _
      | leaf => exact False.elim h
      | stem _ => exact False.elim h
      | fork a b => exact .fork ((mem_emb p a).mp h.1) ((mem_emb q b).mp h.2)
    · intro h
      cases h with
      | bot => trivial
      | fork h1 h2 => exact ⟨(mem_emb p _).mpr h1, (mem_emb q _).mpr h2⟩

theorem treeReflexive_cont : treeReflexive.Cont cpo :=
  TreeReflexive.cont_of_iso _ _ c_surjective c_incl_iff

/-- **The lazy trees are a least tree-reflexive object.** -/
theorem treeReflexive_isLeast : treeReflexive.IsLeast cpo where
  toCont := treeReflexive_cont
  app_sup a z := by
    apply cpo.le_antisymm
    · intro e he
      obtain ⟨n, p, q, hp, hq, hle⟩ := he
      refine cpo.le_sup (treeReflexive_cont.approx_chain a z) n e ?_
      have h1 : Incl (Kleene.emb c p) a := fun e he => a.ideal.down ((mem_emb p e).mp he) hp
      have h2 : Incl (Kleene.emb c q) z := fun e he => z.ideal.down ((mem_emb q e).mp he) hq
      refine treeReflexive_cont.approx_mono n h1 h2 e ?_
      show (Kleene.approx c d n (Kleene.emb c p) (Kleene.emb c q)).mem e
      rw [Kleene.approx_emb c d d_c]
      exact (mem_emb _ e).mpr hle
    · exact cpo.sup_le (treeReflexive_cont.approx_chain a z)
        (fun n => treeReflexive_cont.approx_le_app n a z)

/-- `Lazy.easyReflexive` has the same `c` and `d`, so it is continuous too. -/
theorem easyReflexive_cont : easyReflexive.Cont cpo :=
  TreeReflexive.cont_of_iso _ _ c_surjective c_incl_iff

/-- **The non-least structure is not least** for inclusion: only its
application is at fault. -/
theorem easyReflexive_not_isLeast : ¬ easyReflexive.IsLeast cpo := fun h =>
  appE_ne_app (treeReflexive_isLeast.app_unique h rfl rfl)

/-- **No ω-cpo on the lazy trees makes `Lazy.easyReflexive` least**: its
closed theory is not sensible (`Tm.easy_not_sensible`), and every least one is
(`Tm.least_sensible`). -/
theorem easyReflexive_not_least (O : OmegaCPO Lazy) : ¬ easyReflexive.IsLeast O := by
  intro h
  obtain ⟨_, _, hsii, homega, hne, _⟩ := Tm.easy_not_sensible
  exact hne (Tm.least_sensible h hsii homega)

end Lazy

end TreeCalculus

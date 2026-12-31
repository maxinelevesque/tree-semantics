/-!
# Tree calculus: a machine-checked core for its categorical semantics

Self-contained Lean 4 (no Mathlib, no other dependencies). Checked with
Lean 4.34.1 by running `lean TreeCalculus.lean`. There is no `sorry`.

The rules are the five-rule "triage" form of Barry Jay's tree calculus, as
specified at https://treecalcul.us/specification/ .

## Main results

Algebra (any model, `TreeAlgebra`):
* `TreeAlgebra.Poly.abs_spec`      weak exponential (combinatory completeness, in context)
* `TreeAlgebra.Poly.case_spec`     weak coproduct `1 + U + U²`, stable under context
* `TreeAlgebra.stem_inj`, `fork_inj`, `leaf_ne_stem`, ...   constructors injective and disjoint
* `Tree.embed_injective`           rigidity: distinct trees are distinct in every nontrivial model
* `TreeAlgebra.not_extensional`    no nontrivial model is extensional
* `TreeAlgebra.exists_not_factorable`   forced partiality: some element is no leaf, stem or fork

Values (`Tree`, `Tree.Eval`):
* `Tree.Eval.det`                  application is a partial function
* `Tree.pca`                       trees form a partial combinatory algebra
* `Tree.intensional_observation`   behaviourally equal programs can be told apart

Rewriting (`Tm`, with variables):
* `Tm.par_diamond`, `Tm.red_confluent`, `Tm.church_rosser`   confluence
* `Tm.consistent`, `Tm.termModel_nontrivial`                 a nontrivial model exists
* `Tm.Par.subst`, `Tree.uniform`   substitutivity and uniformity in hypotheses
* `Tm.par_triage_var`, `Tm.var_not_factorable`   triage is stuck on a variable
* `Tree.Eval.red`                  evaluation on trees is simulated by reduction

Lazy trees, by finite approximation (`PT`, `Tm.sem`, `Tm.Approx`):
* `Tm.sem_approx`, `Tm.sem_complete`, `Tm.sem_ne_bot_iff`   adequacy
* `Tm.btTheory`                    the theory of the lazy-tree model
* `Tm.bt_consistent`, `Tm.bteq_of_not_hnf`   it is consistent and sensible
* `Tm.bt_maximal`                  it is maximal (Hilbert-Post complete)
* `Tm.sensible_le_bt`              it contains every consistent sensible theory
* `Tm.conv_ne_bteq`                it is strictly larger than the bare five-rule theory

Code versus behaviour (`Tree.Pred`, `Tree.PER`):
* `Tree.PER.arrow`, `Tree.PER.prod`, `Tree.natPER`   function spaces, products, numbers
* `Tree.probeTotal_not_extensional`   a reflective test is a map on code, not on behaviours

Equational logic:
* `Tm.conv_iff_valid`              convertibility is validity in all tree algebras

The lazy-tree model as a completed object (`Lazy`, ideals of partial trees):
* `Lazy.instTreeAlgebra`           lazy trees form a total tree algebra
* `Lazy.shape`, `Lazy.c_injective`, `Lazy.c_surjective`   `D ≅ (1 + D + D × D)⊥`
* `Lazy.treeReflexive`             application is the evaluator on that decomposition
* `Tm.mem_den_iff_approx`, `Tm.den_eq_iff`, `Tm.den_eq_bot_iff`   adequacy in the model
* `TreeReflexive.toTreeAlgebra`    any tree-reflexive object is a tree algebra

Programming with trees (`Tree.Expr`):
* `Tree.Expr.abs_spec`             call-by-value combinatory completeness, with parameters
* `Tree.second_recursion`          Kleene's second recursion theorem
* `Tree.cata`                      structural recursion
* `Tree.exists_eq`                 a tree that decides equality of trees
* `Tree.nat_iter`                  iteration over the numerals `△ⁿ△`
* `Tree.rice`                      Rice's theorem: tests that respect behaviour are constant
* `Tree.arrow_not_decidable`       no nontrivial function type is a runnable predicate

The code modality (`Tree.PER.box`, `Tree.Typed`):
* `Tree.box_T`, `Tree.box_4`, `Tree.box_K`   the modal laws that hold
* `Tree.id_not_quote`              the one that fails
* `Tree.box_arrow_iff`             maps out of `□A` are exactly maps on code
* `Tree.abstraction`               abstraction theorem for the typing rules
* `Tree.rewrite_sound`             the optimizer's licence
* `Tree.probe_not_sem`             why code and behaviour variables must be kept apart

First-order programs over trees (`Tree.FO`, `Tree.Run`):
* `Tree.fo_representable`          every first-order program is represented by a tree
* `Tree.app_definable`             application is exactly a first-order program
* `Tree.representable_definable`   every tree-represented function is first-order definable

More on code, behaviour and partiality:
* `Tree.no_canonical_code`         no tree picks canonical codes: `□A → A` does not split
* `Tree.exists_divergent`          application on trees is genuinely partial
* `Tree.eager_incomplete`          eager evaluation is strictly less defined than reduction

Dependent types (`Tree.Fam`):
* `Tree.PER.pi`, `Tree.PER.sigma`, `Tree.PER.eqv`, `Tree.PER.refine`
* `Tree.pi_intro`, `Tree.pi_elim`, `Tree.pi_funext`, `Tree.eqv_transport`
* `Tree.Fam.ofBox`                 families over code need no compatibility condition

Cartesian closure at the behaviour level:
* `Tree.id_typed`, `Tree.comp_typed`   identity and composition
* `Tree.curry_typed`, `Tree.uncurry_typed`, `Tree.curry_beta`, `Tree.uncurry_curry`

Cost (`Tree.EvalC`):
* `Tree.EvalC.det`                 the number of steps is determined by the two trees
* `Tree.EvalC.ap`, `Tree.eval_iff_ap`   the fuel evaluator is complete, with cost as the bound
* `Tree.Expr.lam_cost`             abstraction costs the body plus a static overhead

The Kleene algebra of first-order programs (`Tree.KApp`):
* `Tree.eval_run`                  a first-order self-interpreter simulates every run
* `Tree.exists_universal`, `Tree.interp_iff`   a universal tree, exact on every code
* `Tree.kleene_equivalence`        the identity on trees is an applicative morphism both ways
* `Tree.kleene_pca`, `Tree.KApp.det`   that algebra is a partial combinatory algebra
* `Tree.kapp_progOf_iff`           the program for a tree computes exactly what the tree does

Partial recursive functions on numbers (`PRec`):
* `Tree.prec_representable`        every partial recursive function is represented by a tree
* `Tree.prec_exact`, `Tree.prec_exact_num`   and is the graph of a tree, exactly

A typed calculus with its own syntax (`Tree.Ty`, `Tree.HasType`):
* `Tree.HasType.sound`             every typing rule is sound for the PER model
* `Tree.HasType.terminates`        closed typed expressions have values
* `Tree.HasType.canonical_bool`, `Tree.HasType.canonical_nat`   canonicity
* `Tree.HasType.rewrite`           rewriting in a behaviour position is sound
* `Tree.exists_iter`, `Tree.HasType.iter_computes`   the iteration constant computes iteration
* `Tree.eq_typed`, `Tree.eq_not_extensional`   equality of code is typable only on boxed types
* `Tree.box_lift`                  code is projective
* `Tree.checker_not_arrow`         a runnable type is never a nontrivial function type
* `Tm.normal_closed`               closed normal forms are exactly the trees

The realizability tripos (`Tree.RPred`, `Tree.Entails`):
* `Tree.entails_iff_kleene`        the tripos of trees is the tripos of the Kleene algebra
* `Tree.Ent.trans`, `Tree.and_intro`, `Tree.or_elim`, `Tree.imp_adj`   Heyting fibres
* `Tree.ex_adj`, `Tree.all_adj`, `Tree.ex_beck_chevalley`, `Tree.all_beck_chevalley`
* `Tree.generic_spec`              the generic predicate
* `Tree.lem_iff_decidable`, `Tree.lem_fails`   excluded middle holds exactly for decidable code

Assemblies (`Tree.Asm`):
* `Asm.pair_unique`, `Asm.eqzLift_unique`, `Asm.toOne_unique`   finite limits
* `Asm.ev_curry`, `Asm.curry_unique`   exponentials
* `Asm.natRec_unique`              the natural numbers object
* `Asm.toNabla_unique`             codiscrete assemblies
* `Asm.covMap_cover`, `Asm.partitioned_projective`, `Asm.prod_partitioned`, `Asm.eqz_partitioned`
* `Asm.per_hom_iff`, `Asm.modest_iso`   partial equivalence relations are the modest sets
* `Asm.box_cover`                  code is a projective cover of behaviour
* `Asm.im_factor`, `Asm.weak_exponential`, `Asm.nno_hom_computable`, `Asm.not_all_tracked`

The realizability topos as a category (`Tree.RObj`):
* `RObj.FRel`, `RObj.idRel`, `RObj.comp`   objects, functional relations, identity, composition
* `RObj.comp_id`, `RObj.id_comp`, `RObj.comp_assoc`, `RObj.comp_congr`   the category laws
* `RObj.ofAsm`, `RObj.omega`       assemblies as objects; the object of truth values
* `RObj.toOne_unique`              the terminal object
* `RObj.fst_pair`, `RObj.snd_pair`, `RObj.pair_unique`   binary products
* `RObj.classification`            the object of truth values classifies strict predicates
* `RObj.incl_mono`, `RObj.factor_unique`   subobjects cut out by strict predicates
* `RObj.classifier_pullback`, `RObj.chi_unique`   the subobject classifier, as a pullback of "true"
* `RObj.eqz_cond`, `RObj.eqz_universal`   equalizers
* `RObj.power_object`              power objects
* `RObj.mono_injective`, `RObj.mono_is_subobject`   every monomorphism is such a subobject

Free and initial algebras; resources; discreteness:
* `Tm.lift_unique`, `Tm.termModel_initial`   the term model is the free tree algebra
* `Tree.Eval.redV`                 eager evaluation copies only normal forms
* `Asm.modest_iff_discrete`        modest assemblies are the discrete ones

Eager evaluation against lazy meaning:
* `Tree.Eval.den`                  eager results are correct for the lazy model
* `Tm.den_eq_tree_iff`             a term means a finite tree exactly when it reduces to it
* `Tree.same_meaning_same_value`   equal lazy meaning and two eager values give equal values
* `Tree.lazy_value_no_eager_value` the gap is real
* `Tree.typed_same_meaning`, `Tree.typed_den`   types close the gap

Assemblies inside the topos; dependent rules; copies:
* `RObj.graph_faithful`, `RObj.graph_full`, `RObj.graph_comp`   assemblies embed fully and faithfully
* `RObj.covRel_cover`              every object of the topos is covered by a partitioned assembly
* `Tree.DTyped.sound`              typing rules with dependent function types
* `Tree.DTyped.sound_coherent`     their types contain types coherent over the context
* `Tree.Expr.lam_copies`           how often a closure copies its argument
* `Tree.fold_unique`               trees are the initial algebra of `X ↦ 1 + X + X²`

Tree application is partial recursive (`Tree.mstep`, `Tree.code`, `Tree.evalP`):
* `Tree.Eval.machine`              an abstract machine simulates evaluation
* `Tree.code_injective`            a coding of trees as numbers
* `Tree.stepU_spec`, `Tree.U.toPRec_ev`   the machine step on codes is partial recursive
* `Tree.app_partrec`               tree application is partial recursive on codes
* `Tree.church_turing`             trees compute exactly the partial recursive functions
                                   (equal graphs, both directions)
* `Tree.machine_sound`, `PRec.Ev.det`, `Tree.app_partrec_iff`   the numeric step is exact
* `RObj.partitioned_projective`    partitioned assemblies are projective in the topos
* `Tree.computable_iff`            trees, first-order programs and Kleene codes have the same graphs

Kleene's first algebra on the numbers (`Tree.KNat`):
* `Tree.code_surjective`           coding is a bijection between trees and numbers
* `Tree.exists_quote`, `Tree.exists_unquote`   coding and decoding are programs
* `Tree.knat_universal_exact`      every partial recursive function has an index with
                                   exactly its graph (`Tree.knat_universal`: inclusion form)
* `Tree.knat_smn_exact`            parametrization, exactly (`Tree.knat_smn`: inclusion form)
* `Tree.knat_universal_inclusion_loose`   the inclusion form does not determine the function
* `Tree.knat_pca`, `Tree.knat_code`   a partial combinatory algebra, isomorphic to the trees
* `Tree.entN_iff`                  its realizability tripos is the tripos over trees

Independence of the enumeration; presentation by partitioned assemblies:
* `Tree.kleene_translate`, `Tree.entK_indep`   any two Kleene algebras have the same tripos
* `Tree.entK_iff_trees`            and it is the tripos of the tree calculus
* `Tree.KleeneAlgExact`, `Tree.kleene_translate_exact`   exact algebras translate exactly:
                                   one index maps each index to one with the same graph
* `Tree.ExactMor`, `Tree.kleene_iso`, **`Tree.trees_iso_kleene`**   coding and decoding are
                                   mutually inverse exact applicative morphisms between the
                                   trees and any exact Kleene algebra
* `RObj.mor_lift`, `RObj.mor_lift_unique`, `RObj.mor_of_tracked`   morphisms of the topos are
                                   tracked functions between partitioned covers, up to equality

Exact compilation:
* `Tree.comp_exact`, `Tree.fo_exact`   compiled code computes nothing the source does not
* `Tree.exact_correspondence`      graphs of trees = graphs of well-formed first-order programs

Resources, recursion, dependent contexts:
* `Tree.EvalS.size_le`             each use of the S rule at most doubles the result
* `Tree.affine_linear`, `Tree.id_affine`   without copying, evaluation is linear in the input
* `Tree.second_recursion_cost`, `Tree.lob`   the Löb rule for partial correctness
* `Tree.lob_total_fails`           the unrestricted Löb rule is unsound for total types
* `Tree.CtxR.Coherent.snoc`        extending a coherent context by a coherent type
* `Tree.dlam`, `Tree.dapp`         function types in coherent contexts whose types depend on values
* `Tree.snoc_incoherent`           without fibre coherence, extension breaks symmetry

Discrete objects:
* `RObj.discrete_iff`              discrete objects are exactly the quotients of tree predicates
* `RObj.per_discrete`, `RObj.nabla2_not_discrete`   behaviours are discrete; `∇2` is not

The topos as a category with equations:
* `RObj.Mor`, `RObj.Mor.id_comp`, `RObj.Mor.comp_id`, `RObj.Mor.assoc`   morphisms as a quotient;
                                   the category laws as equalities
* `RObj.Mor.toOne_unique`          the terminal object, in that form

## Not formalized here

The exact completion as an abstract universal construction (its concrete
content, the presentation by partitioned assemblies, is proved); the
universal property of the first-order core as a statement about categories
(the exact correspondence of maps is proved); a typed linear calculus (its
resource theorem is proved); an abstract definition of topos to instantiate. See the accompanying note.
-/
namespace TreeCalculus

universe u v

/-- A tree algebra: a constant `node` (written `△`) and a binary application
satisfying the five equations of triage calculus. -/
class TreeAlgebra (A : Type u) where
  node : A
  app : A → A → A
  ruleK : ∀ y z, app (app (app node node) y) z = y
  ruleS : ∀ x y z,
    app (app (app node (app node x)) y) z = app (app x z) (app y z)
  ruleLeaf : ∀ w x y,
    app (app (app node (app (app node w) x)) y) node = w
  ruleStem : ∀ w x y u,
    app (app (app node (app (app node w) x)) y) (app node u) = app x u
  ruleFork : ∀ w x y u v,
    app (app (app node (app (app node w) x)) y) (app (app node u) v)
      = app (app y u) v

namespace TreeAlgebra

scoped infixl:70 " ⬝ " => TreeAlgebra.app
scoped notation "△" => TreeAlgebra.node

variable {A : Type u} [TreeAlgebra A]

/-- The combinator `K = △ △`. -/
def K : A := △ ⬝ △
/-- The identity `I = △ (△ (△ △)) △`. -/
def I : A := △ ⬝ (△ ⬝ (△ ⬝ △)) ⬝ △
/-- `S x y = △ (△ x) y`. -/
def S (x y : A) : A := △ ⬝ (△ ⬝ x) ⬝ y
/-- `triage w x y = △ (△ w x) y`. -/
def triage (w x y : A) : A := △ ⬝ (△ ⬝ w ⬝ x) ⬝ y

@[simp] theorem K_app (y z : A) : K ⬝ y ⬝ z = y := ruleK y z
@[simp] theorem S_app (x y z : A) : S x y ⬝ z = x ⬝ z ⬝ (y ⬝ z) := ruleS x y z
@[simp] theorem I_app (z : A) : I ⬝ z = z := by
  show △ ⬝ (△ ⬝ (△ ⬝ △)) ⬝ △ ⬝ z = z
  rw [ruleS, ruleK]
@[simp] theorem triage_leaf (w x y : A) : triage w x y ⬝ △ = w := ruleLeaf w x y
@[simp] theorem triage_stem (w x y u : A) : triage w x y ⬝ (△ ⬝ u) = x ⬝ u :=
  ruleStem w x y u
@[simp] theorem triage_fork (w x y u v : A) :
    triage w x y ⬝ (△ ⬝ u ⬝ v) = y ⬝ u ⬝ v := ruleFork w x y u v

/-! ## Constructors are injective and, in a nontrivial algebra, disjoint -/

/-- An algebra is nontrivial when it has two distinct elements. -/
def IsNontrivial (A : Type u) : Prop := ∃ a b : A, a ≠ b

theorem stem_inj {u u' : A} (h : (△ : A) ⬝ u = △ ⬝ u') : u = u' := by
  have := congrArg (fun t => triage (△ : A) I △ ⬝ t) h
  simpa using this

theorem fork_inj {u v u' v' : A} (h : (△ : A) ⬝ u ⬝ v = △ ⬝ u' ⬝ v') :
    u = u' ∧ v = v' := by
  have h1 := congrArg (fun t => triage (△ : A) △ K ⬝ t) h
  have h2 := congrArg (fun t => triage (△ : A) △ (K ⬝ I) ⬝ t) h
  constructor
  · simpa using h1
  · simpa using h2

theorem leaf_ne_stem (hA : IsNontrivial A) (u : A) : (△ : A) ≠ △ ⬝ u := by
  intro h
  obtain ⟨a, b, hab⟩ := hA
  apply hab
  have := congrArg (fun t => triage a (K ⬝ b) △ ⬝ t) h
  simpa using this

theorem leaf_ne_fork (hA : IsNontrivial A) (u v : A) : (△ : A) ≠ △ ⬝ u ⬝ v := by
  intro h
  obtain ⟨a, b, hab⟩ := hA
  apply hab
  have := congrArg (fun t => triage a △ (K ⬝ (K ⬝ b)) ⬝ t) h
  simpa using this

theorem stem_ne_fork (hA : IsNontrivial A) (t u v : A) :
    (△ : A) ⬝ t ≠ △ ⬝ u ⬝ v := by
  intro h
  obtain ⟨a, b, hab⟩ := hA
  apply hab
  have := congrArg (fun s => triage △ (K ⬝ a) (K ⬝ (K ⬝ b)) ⬝ s) h
  simpa using this

/-! ## No nontrivial tree algebra is extensional -/

/-- A second identity, `△ (△ (△ △)) (△ △)`. -/
def I' : A := △ ⬝ (△ ⬝ (△ ⬝ △)) ⬝ (△ ⬝ △)

@[simp] theorem I'_app (z : A) : I' ⬝ z = z := by
  show △ ⬝ (△ ⬝ (△ ⬝ △)) ⬝ (△ ⬝ △) ⬝ z = z
  rw [ruleS, ruleK]

theorem I_ne_I' (hA : IsNontrivial A) : (I : A) ≠ I' := by
  intro h
  exact leaf_ne_stem hA △ (fork_inj h).2

/-- Two distinct elements with the same behaviour: extensionality fails. -/
theorem not_extensional (hA : IsNontrivial A) :
    ¬ (∀ f g : A, (∀ z, f ⬝ z = g ⬝ z) → f = g) := by
  intro ext
  exact I_ne_I' hA (ext I I' (fun z => by simp))

/-! ## Fixed points, and elements outside the three shapes -/

/-- A fixed point of `f`, by the usual self-application. -/
def fix (f : A) : A := S (K ⬝ f) (S I I) ⬝ S (K ⬝ f) (S I I)

theorem fix_eq (f : A) : f ⬝ fix f = fix f := by
  show f ⬝ fix f = S (K ⬝ f) (S I I) ⬝ S (K ⬝ f) (S I I)
  rw [S_app, K_app, S_app, I_app]
  rfl

/-- A map that changes the top constructor of every leaf, stem and fork. -/
def swap : A := triage (△ ⬝ △) (K ⬝ △) (K ⬝ (K ⬝ △))

@[simp] theorem swap_leaf : (swap : A) ⬝ △ = △ ⬝ △ := by simp [swap]
@[simp] theorem swap_stem (u : A) : (swap : A) ⬝ (△ ⬝ u) = △ := by simp [swap]
@[simp] theorem swap_fork (u v : A) : (swap : A) ⬝ (△ ⬝ u ⬝ v) = △ := by simp [swap]

/-- An element is factorable when it is a leaf, a stem or a fork. -/
def Factorable (x : A) : Prop :=
  x = △ ∨ (∃ u, x = △ ⬝ u) ∨ (∃ u v, x = △ ⬝ u ⬝ v)

/-- No fixed point of `swap` is a leaf, a stem or a fork. -/
theorem fixedPoint_swap_not_factorable (hA : IsNontrivial A) {x : A}
    (hx : swap ⬝ x = x) : ¬ Factorable x := by
  rintro (h | ⟨u, h⟩ | ⟨u, v, h⟩)
  · subst h
    rw [swap_leaf] at hx
    exact leaf_ne_stem hA △ hx.symm
  · subst h
    rw [swap_stem] at hx
    exact leaf_ne_stem hA u hx
  · subst h
    rw [swap_fork] at hx
    exact leaf_ne_fork hA u v hx

/-- **Forced partiality.** Every nontrivial tree algebra contains an element
that is neither a leaf, nor a stem, nor a fork. -/
theorem exists_not_factorable (hA : IsNontrivial A) : ∃ x : A, ¬ Factorable x :=
  ⟨fix swap, fixedPoint_swap_not_factorable hA (fix_eq swap)⟩

/-- Contrapositive form used for maximality: a tree algebra in which the
canonical divergent element `fix swap` is factorable is trivial. -/
theorem trivial_of_fix_swap_factorable (h : Factorable (fix (swap : A))) :
    ¬ IsNontrivial A :=
  fun hA => fixedPoint_swap_not_factorable hA (fix_eq swap) h



/-! ## Combinatory completeness, with parameters -/

/-- Polynomials over an algebra `A` in variables `V`. -/
inductive Poly (A : Type u) (V : Type v) where
  | var : V → Poly A V
  | const : A → Poly A V
  | app : Poly A V → Poly A V → Poly A V

namespace Poly

/-- Evaluate a polynomial under an assignment of the variables. -/
def eval (ρ : V → A) : Poly A V → A
  | var x => ρ x
  | const a => a
  | app p q => eval ρ p ⬝ eval ρ q

/-- Extend an assignment by a value for the newest variable `none`. -/
def ext (ρ : V → A) (a : A) : Option V → A
  | none => a
  | some x => ρ x

/-- Bracket abstraction of the newest variable. Uses only `△` and application. -/
def abs : Poly A (Option V) → Poly A V
  | var none => const I
  | var (some x) => app (const K) (var x)
  | const a => app (const K) (const a)
  | app p q => app (app (const △) (app (const △) (abs p))) (abs q)

/-- **Weak exponential.** Every polynomial map in one more variable is
represented by application, uniformly in the remaining variables. -/
theorem abs_spec (ρ : V → A) (p : Poly A (Option V)) (a : A) :
    eval ρ (abs p) ⬝ a = eval (ext ρ a) p := by
  induction p with
  | var x => cases x <;> simp [abs, eval, ext]
  | const b => simp [abs, eval]
  | app p q ihp ihq =>
    show △ ⬝ (△ ⬝ eval ρ (abs p)) ⬝ eval ρ (abs q) ⬝ a = _
    rw [ruleS, ihp, ihq]
    rfl

/-- The polynomial implementing case analysis on leaf, stem and fork. -/
def case (a : Poly A V) (b : Poly A (Option V)) (c : Poly A (Option (Option V))) :
    Poly A V :=
  app (app (const △) (app (app (const △) a) (abs b))) (abs (abs c))

/-- **Weak coproduct, stable under context.** Given a value for leaves, a map
for stems and a map for forks, each depending on parameters, there is a
polynomial in the parameters that performs the case analysis. -/
theorem case_spec (ρ : V → A) (a : Poly A V) (b : Poly A (Option V))
    (c : Poly A (Option (Option V))) :
    eval ρ (case a b c) ⬝ △ = eval ρ a
    ∧ (∀ u, eval ρ (case a b c) ⬝ (△ ⬝ u) = eval (ext ρ u) b)
    ∧ (∀ u v, eval ρ (case a b c) ⬝ (△ ⬝ u ⬝ v) = eval (ext (ext ρ u) v) c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ruleLeaf _ _ _
  · intro u
    show △ ⬝ (△ ⬝ eval ρ a ⬝ eval ρ (abs b)) ⬝ eval ρ (abs (abs c)) ⬝ (△ ⬝ u) = _
    rw [ruleStem, abs_spec]
  · intro u v
    show △ ⬝ (△ ⬝ eval ρ a ⬝ eval ρ (abs b)) ⬝ eval ρ (abs (abs c)) ⬝ (△ ⬝ u ⬝ v) = _
    rw [ruleFork, abs_spec, abs_spec]

end Poly

end TreeAlgebra

/-! ## The values: finite trees -/

/-- Finite trees whose nodes have zero, one or two children. These are the
normal forms of tree calculus. -/
inductive Tree where
  | leaf : Tree
  | stem : Tree → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

namespace Tree
open TreeAlgebra

/-- The interpretation of a tree in any tree algebra. -/
def embed {A : Type u} [TreeAlgebra A] : Tree → A
  | leaf => △
  | stem t => △ ⬝ embed t
  | fork t s => △ ⬝ embed t ⬝ embed s

/-- **Rigidity.** In a nontrivial tree algebra, distinct trees denote distinct
elements: no model can identify two normal forms without collapsing. -/
theorem embed_injective {A : Type u} [TreeAlgebra A] (hA : IsNontrivial A) :
    ∀ t s : Tree, (embed t : A) = embed s → t = s := by
  intro t
  induction t with
  | leaf =>
    intro s h
    cases s with
    | leaf => rfl
    | stem s => exact absurd h (leaf_ne_stem hA _)
    | fork s r => exact absurd h (leaf_ne_fork hA _ _)
  | stem t ih =>
    intro s h
    cases s with
    | leaf => exact absurd h.symm (leaf_ne_stem hA _)
    | stem s => rw [ih s (stem_inj h)]
    | fork s r => exact absurd h (stem_ne_fork hA _ _ _)
  | fork t r iht ihr =>
    intro s h
    cases s with
    | leaf => exact absurd h.symm (leaf_ne_fork hA _ _)
    | stem s => exact absurd h.symm (stem_ne_fork hA _ _ _)
    | fork s q =>
      obtain ⟨h1, h2⟩ := fork_inj h
      rw [iht s h1, ihr q h2]

/-- Collapse form of rigidity: identifying two distinct trees forces the
algebra to be trivial. -/
theorem trivial_of_identified {A : Type u} [TreeAlgebra A] {t s : Tree}
    (hts : t ≠ s) (h : (embed t : A) = embed s) : ¬ IsNontrivial A :=
  fun hA => hts (embed_injective hA t s h)

/-! ### Evaluation as one recursive program on trees

`Eval a b c` says that applying the tree `a` to the tree `b` yields `c`. The
seven clauses are the five rules plus the two constructor cases. Read as
defunctionalization: `fork leaf y` is a K-closure, `fork (stem x) y` an
S-closure, `fork (fork w x) y` a triage closure, and `Eval` is `apply`. -/
inductive Eval : Tree → Tree → Tree → Prop where
  | leaf (z) : Eval leaf z (stem z)
  | stem (u z) : Eval (stem u) z (fork u z)
  | k (y z) : Eval (fork leaf y) z y
  | s {x y z xz yz r} :
      Eval x z xz → Eval y z yz → Eval xz yz r → Eval (fork (stem x) y) z r
  | tleaf (w x y) : Eval (fork (fork w x) y) leaf w
  | tstem {w x y u r} : Eval x u r → Eval (fork (fork w x) y) (stem u) r
  | tfork {w x y u v yu r} :
      Eval y u yu → Eval yu v r → Eval (fork (fork w x) y) (fork u v) r

/-- Evaluation is deterministic: application is a partial function. -/
theorem Eval.det {a b c c' : Tree} (h : Eval a b c) (h' : Eval a b c') : c = c' := by
  induction h generalizing c' with
  | leaf z => cases h'; rfl
  | stem u z => cases h'; rfl
  | k y z => cases h'; rfl
  | s _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s h1 h2 h3 =>
      have e1 := ih1 h1
      have e2 := ih2 h2
      subst e1 e2
      exact ih3 h3
  | tleaf w x y => cases h'; rfl
  | tstem _ ih => cases h' with | tstem h1 => exact ih h1
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      have e1 := ih1 h1
      subst e1
      exact ih2 h2

/-- The tree for `K`. -/
def kT : Tree := stem leaf
/-- The tree for `S`: applied to `a` it yields `stem (stem a)`. -/
def sT : Tree := fork (stem (fork leaf leaf)) leaf

/-- **The trees form a partial combinatory algebra.** -/
theorem pca :
    (∀ a b, ∃ ka, Eval kT a ka ∧ Eval ka b a)
    ∧ (∀ a b, ∃ sa sab, Eval sT a sa ∧ Eval sa b sab
        ∧ ∀ c ac bc r, Eval a c ac → Eval b c bc → Eval ac bc r → Eval sab c r) := by
  refine ⟨?_, ?_⟩
  · intro a b
    exact ⟨fork leaf a, Eval.stem _ _, Eval.k _ _⟩
  · intro a b
    refine ⟨stem (stem a), fork (stem a) b, ?_, Eval.stem _ _, ?_⟩
    · exact Eval.s (Eval.k _ _) (Eval.leaf _) (Eval.leaf _)
    · intro c ac bc r h1 h2 h3
      exact Eval.s h1 h2 h3

/-- A fuel-bounded evaluator, for running examples. -/
def ap : Nat → Tree → Tree → Option Tree
  | 0, _, _ => none
  | _ + 1, leaf, z => some (stem z)
  | _ + 1, stem u, z => some (fork u z)
  | _ + 1, fork leaf y, _ => some y
  | n + 1, fork (stem x) y, z =>
    match ap n x z, ap n y z with
    | some xz, some yz => ap n xz yz
    | _, _ => none
  | _ + 1, fork (fork w _) _, leaf => some w
  | n + 1, fork (fork _ x) _, stem u => ap n x u
  | n + 1, fork (fork _ _) y, fork u v =>
    match ap n y u with
    | some yu => ap n yu v
    | none => none

/-- The evaluator only returns results justified by `Eval`. -/
theorem ap_sound : ∀ (n : Nat) (a b c : Tree), ap n a b = some c → Eval a b c := by
  intro n
  induction n with
  | zero => intro a b c h; simp [ap] at h
  | succ n ih =>
    intro a b c h
    match a, b with
    | leaf, z => simp [ap] at h; subst h; exact Eval.leaf _
    | stem u, z => simp [ap] at h; subst h; exact Eval.stem _ _
    | fork leaf y, z => simp [ap] at h; subst h; exact Eval.k _ _
    | fork (stem x) y, z =>
      simp only [ap] at h
      cases hx : ap n x z with
      | none => simp [hx] at h
      | some xz =>
        cases hy : ap n y z with
        | none => simp [hx, hy] at h
        | some yz =>
          simp [hx, hy] at h
          exact Eval.s (ih _ _ _ hx) (ih _ _ _ hy) (ih _ _ _ h)
    | fork (fork w x) y, leaf => simp [ap] at h; subst h; exact Eval.tleaf _ _ _
    | fork (fork w x) y, stem u => simp only [ap] at h; exact Eval.tstem (ih _ _ _ h)
    | fork (fork w x) y, fork u v =>
      simp only [ap] at h
      cases hy : ap n y u with
      | none => simp [hy] at h
      | some yu =>
        simp [hy] at h
        exact Eval.tfork (ih _ _ _ hy) (ih _ _ _ h)

/-! ### The worked example from the specification: boolean negation -/

def ff : Tree := leaf
def tt : Tree := stem leaf
/-- `not = △ (△ (△ △) (△ △ △)) △`. -/
def notT : Tree := fork (fork (stem leaf) (fork leaf leaf)) leaf

example : ap 3 notT ff = some tt := by decide
example : ap 3 notT tt = some ff := by decide
theorem not_ff : Eval notT ff tt := ap_sound 3 _ _ _ (by decide)
theorem not_tt : Eval notT tt ff := ap_sound 3 _ _ _ (by decide)

/-! ### Counting programs: Motzkin numbers -/

/-- Number of nodes. -/
def size : Tree → Nat
  | leaf => 1
  | stem t => size t + 1
  | fork t s => size t + size s + 1

/-- All trees with exactly `n + 1` nodes, by fuel-bounded enumeration. -/
def ofSize : Nat → List Tree
  | 0 => [leaf]
  | n + 1 =>
    (ofSize n).map stem ++
    (List.range (n + 1)).attach.flatMap fun ⟨i, hi⟩ =>
      have : i < n + 1 := List.mem_range.mp hi
      have : n - 1 - i + 1 < n + 1 + 1 := by omega
      if h : i + 1 ≤ n then
        (ofSize i).flatMap fun t => (ofSize (n - 1 - i)).map fun s => fork t s
      else []

end Tree

/-! ## Terms, parallel reduction and confluence -/

/-- Terms of tree calculus, with variables. Variables model hypotheses:
elements about which nothing is known. -/
inductive Tm (α : Type u) where
  | L : Tm α
  | V : α → Tm α
  | A : Tm α → Tm α → Tm α

namespace Tm
scoped infixl:70 " ∙ " => Tm.A

variable {α : Type u}

/-- Parallel reduction: contract any set of redexes at once, including redexes
nested inside the retained arguments of a contracted redex. -/
inductive Par : Tm α → Tm α → Prop where
  | leaf : Par L L
  | var (n) : Par (V n) (V n)
  | app {f f' a a'} : Par f f' → Par a a' → Par (f ∙ a) (f' ∙ a')
  | k {y y'} (z) : Par y y' → Par (L ∙ L ∙ y ∙ z) y'
  | s {x x' y y' z z'} : Par x x' → Par y y' → Par z z' →
      Par (L ∙ (L ∙ x) ∙ y ∙ z) (x' ∙ z' ∙ (y' ∙ z'))
  | tl {w w'} (x y) : Par w w' → Par (L ∙ (L ∙ w ∙ x) ∙ y ∙ L) w'
  | ts {x x' u u'} (w y) : Par x x' → Par u u' →
      Par (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u)) (x' ∙ u')
  | tf {y y' u u' v v'} (w x) : Par y y' → Par u u' → Par v v' →
      Par (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u ∙ v)) (y' ∙ u' ∙ v')

theorem Par.refl : ∀ t : Tm α, Par t t
  | L => .leaf
  | V n => .var n
  | f ∙ a => .app (Par.refl f) (Par.refl a)

/-- Complete development: contract every redex present in the term. -/
def cd : Tm α → Tm α
  | L => L
  | V n => V n
  | L ∙ L ∙ y ∙ _ => cd y
  | L ∙ (L ∙ x) ∙ y ∙ z => cd x ∙ cd z ∙ (cd y ∙ cd z)
  | L ∙ (L ∙ w ∙ _) ∙ _ ∙ L => cd w
  | L ∙ (L ∙ _ ∙ x) ∙ _ ∙ (L ∙ u) => cd x ∙ cd u
  | L ∙ (L ∙ _ ∙ _) ∙ y ∙ (L ∙ u ∙ v) => cd y ∙ cd u ∙ cd v
  | f ∙ a => cd f ∙ cd a


/-! ### Inversion for the stuck shapes -/

theorem par_L {t : Tm α} (h : Par L t) : t = L := by cases h; rfl

theorem par_V {n : α} {t : Tm α} (h : Par (V n) t) : t = V n := by cases h; rfl

theorem par_L1 {a t : Tm α} (h : Par (L ∙ a) t) : ∃ a', t = L ∙ a' ∧ Par a a' := by
  cases h with
  | app hf ha => cases hf; exact ⟨_, rfl, ha⟩

theorem par_L2 {a b t : Tm α} (h : Par (L ∙ a ∙ b) t) :
    ∃ a' b', t = L ∙ a' ∙ b' ∧ Par a a' ∧ Par b b' := by
  cases h with
  | app hf hb =>
    obtain ⟨a', rfl, ha⟩ := par_L1 hf
    exact ⟨_, _, rfl, ha, hb⟩

/-- **Triangle property.** Every parallel reduct of `t` reduces in one
parallel step to the complete development `cd t`. -/
theorem par_cd : ∀ (t t' : Tm α), Par t t' → Par t' (cd t) := by
  intro t
  induction t using cd.induct with
  | case1 => intro t' h; cases h; exact Par.leaf
  | case2 n => intro t' h; cases h; exact Par.var n
  | case3 y a ih =>
    intro t' h
    rw [cd.eq_3]
    cases h with
    | app hf ha =>
      obtain ⟨p, y', rfl, hp, hy⟩ := par_L2 hf
      cases par_L hp
      exact Par.k _ (ih _ hy)
    | k _ hy => exact ih _ hy
  | case4 x y z ihx ihz ihy =>
    intro t' h
    rw [cd.eq_4]
    cases h with
    | app hf ha =>
      obtain ⟨p, y', rfl, hp, hy⟩ := par_L2 hf
      obtain ⟨x', rfl, hx⟩ := par_L1 hp
      exact Par.s (ihx _ hx) (ihy _ hy) (ihz _ ha)
    | s hx hy hz =>
      exact Par.app (Par.app (ihx _ hx) (ihz _ hz)) (Par.app (ihy _ hy) (ihz _ hz))
  | case5 w a a1 ihw =>
    intro t' h
    rw [cd.eq_5]
    cases h with
    | app hf ha =>
      cases par_L ha
      obtain ⟨p, y', rfl, hp, hy⟩ := par_L2 hf
      obtain ⟨w', x', rfl, hw, hx⟩ := par_L2 hp
      exact Par.tl _ _ (ihw _ hw)
    | tl _ _ hw => exact ihw _ hw
  | case6 a x a1 u ihx ihu =>
    intro t' h
    rw [cd.eq_6]
    cases h with
    | app hf ha =>
      obtain ⟨u', rfl, hu⟩ := par_L1 ha
      obtain ⟨p, y', rfl, hp, hy⟩ := par_L2 hf
      obtain ⟨w', x', rfl, hw, hx⟩ := par_L2 hp
      exact Par.ts _ _ (ihx _ hx) (ihu _ hu)
    | ts _ _ hx hu => exact Par.app (ihx _ hx) (ihu _ hu)
  | case7 a a1 y u v ihy ihu ihv =>
    intro t' h
    rw [cd.eq_7]
    cases h with
    | app hf ha =>
      obtain ⟨u', v', rfl, hu, hv⟩ := par_L2 ha
      obtain ⟨p, y', rfl, hp, hy⟩ := par_L2 hf
      obtain ⟨w', x', rfl, hw, hx⟩ := par_L2 hp
      exact Par.tf _ _ (ihy _ hy) (ihu _ hu) (ihv _ hv)
    | tf _ _ hy hu hv => exact Par.app (Par.app (ihy _ hy) (ihu _ hu)) (ihv _ hv)
  | case8 f a h1 h2 h3 h4 h5 ihf iha =>
    intro t' h
    rw [cd.eq_8 f a h1 h2 h3 h4 h5]
    cases h with
    | app hf ha => exact Par.app (ihf _ hf) (iha _ ha)
    | k _ _ => exact (h1 _ rfl).elim
    | s _ _ _ => exact (h2 _ _ rfl).elim
    | tl _ _ _ => exact (h3 _ _ _ rfl rfl).elim
    | ts _ _ _ _ => exact (h4 _ _ _ _ rfl rfl).elim
    | tf _ _ _ _ _ => exact (h5 _ _ _ _ _ rfl rfl).elim

/-- **Diamond property** of parallel reduction. -/
theorem par_diamond {t a b : Tm α} (ha : Par t a) (hb : Par t b) :
    ∃ c, Par a c ∧ Par b c :=
  ⟨cd t, par_cd t a ha, par_cd t b hb⟩

/-- Reduction: the reflexive transitive closure of parallel reduction. -/
inductive Red : Tm α → Tm α → Prop where
  | refl (t) : Red t t
  | tail {a b c} : Red a b → Par b c → Red a c

theorem Red.single {a b : Tm α} (h : Par a b) : Red a b := .tail (.refl a) h

theorem Red.trans {a b c : Tm α} (h1 : Red a b) (h2 : Red b c) : Red a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hp ih => exact .tail ih hp

theorem Red.app {f f' a a' : Tm α} (hf : Red f f') (ha : Red a a') :
    Red (f ∙ a) (f' ∙ a') := by
  have h1 : Red (f ∙ a) (f' ∙ a) := by
    induction hf with
    | refl => exact .refl _
    | tail _ hp ih => exact .tail ih (Par.app hp (Par.refl a))
  have h2 : Red (f' ∙ a) (f' ∙ a') := by
    induction ha with
    | refl => exact .refl _
    | tail _ hp ih => exact .tail ih (Par.app (Par.refl f') hp)
  exact h1.trans h2

theorem red_strip {a b c : Tm α} (hab : Par a b) (hac : Red a c) :
    ∃ d, Red b d ∧ Par c d := by
  induction hac with
  | refl => exact ⟨b, .refl b, hab⟩
  | tail _ hp ih =>
    obtain ⟨d, hbd, hd⟩ := ih
    obtain ⟨e, he1, he2⟩ := par_diamond hd hp
    exact ⟨e, .tail hbd he1, he2⟩

/-- **Confluence** of reduction. -/
theorem red_confluent {a b c : Tm α} (hab : Red a b) (hac : Red a c) :
    ∃ d, Red b d ∧ Red c d := by
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl c⟩
  | tail _ hp ih =>
    obtain ⟨d, hbd, hcd⟩ := ih hac
    obtain ⟨e, he1, he2⟩ := red_strip hp hbd
    exact ⟨e, he1, .tail hcd he2⟩

/-! ### The equational theory -/

/-- Convertibility: the least congruence containing the five rules. This is
the equational theory of tree calculus on open terms. -/
inductive Conv : Tm α → Tm α → Prop where
  | refl (t) : Conv t t
  | symm {a b} : Conv a b → Conv b a
  | trans {a b c} : Conv a b → Conv b c → Conv a c
  | app {f f' a a'} : Conv f f' → Conv a a' → Conv (f ∙ a) (f' ∙ a')
  | k (y z) : Conv (L ∙ L ∙ y ∙ z) y
  | s (x y z) : Conv (L ∙ (L ∙ x) ∙ y ∙ z) (x ∙ z ∙ (y ∙ z))
  | tl (w x y) : Conv (L ∙ (L ∙ w ∙ x) ∙ y ∙ L) w
  | ts (w x y u) : Conv (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u)) (x ∙ u)
  | tf (w x y u v) : Conv (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u ∙ v)) (y ∙ u ∙ v)

theorem Par.conv {a b : Tm α} (h : Par a b) : Conv a b := by
  induction h with
  | leaf => exact .refl _
  | var n => exact .refl _
  | app _ _ ihf iha => exact .app ihf iha
  | k z _ ih => exact .trans (.k _ z) ih
  | s _ _ _ ihx ihy ihz => exact .trans (.s _ _ _) (.app (.app ihx ihz) (.app ihy ihz))
  | tl x y _ ih => exact .trans (.tl _ x y) ih
  | ts w y _ _ ihx ihu => exact .trans (.ts w _ y _) (.app ihx ihu)
  | tf w x _ _ _ ihy ihu ihv => exact .trans (.tf w x _ _ _) (.app (.app ihy ihu) ihv)

theorem Red.conv {a b : Tm α} (h : Red a b) : Conv a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hp ih => exact .trans ih hp.conv

/-- **Church–Rosser.** Convertible terms have a common reduct. -/
theorem church_rosser {a b : Tm α} (h : Conv a b) : ∃ c, Red a c ∧ Red b c := by
  induction h with
  | refl t => exact ⟨t, .refl t, .refl t⟩
  | symm _ ih => obtain ⟨c, h1, h2⟩ := ih; exact ⟨c, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨c, h1, h2⟩ := ih1
    obtain ⟨d, h3, h4⟩ := ih2
    obtain ⟨e, h5, h6⟩ := red_confluent h2 h3
    exact ⟨e, h1.trans h5, h4.trans h6⟩
  | app _ _ ih1 ih2 =>
    obtain ⟨c, h1, h2⟩ := ih1
    obtain ⟨d, h3, h4⟩ := ih2
    exact ⟨c ∙ d, h1.app h3, h2.app h4⟩
  | k y z => exact ⟨y, .single (.k z (Par.refl y)), .refl y⟩
  | s x y z =>
    exact ⟨_, .single (.s (Par.refl x) (Par.refl y) (Par.refl z)), .refl _⟩
  | tl w x y => exact ⟨w, .single (.tl x y (Par.refl w)), .refl w⟩
  | ts w x y u => exact ⟨_, .single (.ts w y (Par.refl x) (Par.refl u)), .refl _⟩
  | tf w x y u v =>
    exact ⟨_, .single (.tf w x (Par.refl y) (Par.refl u) (Par.refl v)), .refl _⟩

end Tm


end TreeCalculus

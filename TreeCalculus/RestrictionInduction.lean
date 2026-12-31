/-
# Induction for the tree object, and when the tree model is initial

`TreeCalculus.RestrictionNonstd` shows that the axioms of
`TreeCalculus.Restriction` (a cartesian restriction category, a tree object,
least solutions of well-formed programs) do not make the tree model initial: a
model with an element `om = st om` separates `copy` from `id`. This module adds
an induction principle for `D` in two forms and asks what it buys.

* `Induction C`: every restriction idempotent on `D` whose domain contains `lf`
  and is closed under `st` and `fk` is the identity (no proper subalgebra
  among domains of maps).
* `AlgUnique C`: two maps `D ⇀ A` that are homomorphisms to the same algebra
  `1 ⇀ A`, `A ⇀ A`, `A × A ⇀ A` are equal (the uniqueness half of initiality).
  `AlgUniqueTotal` asks this only for total maps.

In every model a family solves `copy` exactly when its function is an algebra
endomorphism of `D`, and the least solution is a restriction idempotent; so
under either axiom `copy` is the identity, in every model, and the witness of
`tree_not_initial` disappears. In the non-standard model both axioms fail, and
so does `AlgUniqueTotal`, which `flat leaf` and `flat (fork leaf leaf)`
violate at `om`.

On initiality itself: a map from the tree model preserving least solutions
(`LeastSolMap`) is unique if it exists, and it exists exactly when the tree
model's equations between programs hold in the target (`TreeSound`). For
concrete models (categories of partial maps on a tree-shaped carrier, as in
`TreeCalculus.RestrictionPar`, that admit the run graphs of programs) each of
`Induction`, `AlgUnique`, `TreeSound` and initiality is equivalent to the
carrier having no junk: every element of `D` is a finite tree.

* `ClosedIdem`, **`Induction`**, `IsAlgHom`, **`AlgUnique`**, `AlgUniqueTotal`   the axioms
* `eq_of_constructors`                    `lf`, `st`, `fk` are jointly epic
* **`copy_isSol_iff`**                    solutions of `copy` are algebra endomorphisms of `D`
* **`copy_eq_id`**                        under either axiom, `copy` and `id` agree in every model
* `TreeSound`                             the tree model's equations hold in `C`
* **`leastSolMap_unique`**, **`leastSolMap_iff`**   initiality is unique, and is `TreeSound`
* `emb`, `NoJunk`, `isAlgHom_iff`, `run_of_runC`, `runRel_emb`
* **`tree_induction`**, **`tree_algUnique`**   the tree model satisfies both axioms
* **`nt_not_induction`**, **`nt_not_algUnique`**, **`nt_not_algUniqueTotal`**
                                          the non-standard model satisfies none of them
* `tree_eq_of_eq`                         every concrete model's equations hold in the tree model
* **`concrete_initial_iff`**              among concrete models: induction ⟺ no junk ⟺ initiality

Not proved here, and in its general form false. The conjecture that the tree
model is initial (equivalently, by `leastSolMap_iff`, that `TreeSound C` holds)
for every abstract model `C` with least solutions and `Induction` and
`AlgUnique` is refuted only by an argument outside Lean. These axioms, with the
category axioms and the schema `HasLeastSolutions`, form a recursively
enumerable first-order theory with the tree model as a model. If every model
satisfied the tree model's equations, then by the completeness theorem the set
of pairs of programs with equal least solutions in the tree model would be the
set of equations provable in that theory, hence recursively enumerable; but
Kleene equality of programs is Π⁰₂-complete (`tree_full`). So some model of
these axioms, necessarily not concrete, separates two programs that the tree
model identifies, and the same holds for any recursively enumerable first-order
strengthening that the tree model satisfies. I have not constructed such a
model. For concrete models the hypothesis that the run graphs are admitted is
used; whether a concrete model whose maps omit some run graph can still have
all least solutions, and then fail `TreeSound` without junk, is not settled.
Existence of homomorphisms out of `D` (the other half of initiality of the
algebra) is not stated.
-/
import TreeCalculus.RestrictionNonstd

namespace TreeCalculus
namespace Restriction

universe u v

open Tree RCat CartRCat

namespace CartRCat

variable {C : Type u} [RCat.{u, v} C] [CartRCat C]

/-- Pairing absorbs the restrictions of its components. -/
theorem pair_rst_rst {X Y Z : C} (a : Hom Z X) (b : Hom Z Y) :
    pair (rst b ≫ a) (rst a ≫ b) = pair a b := by
  symm
  apply pair_uniq
  · rw [pair_fst, r3, assoc, ← assoc (rst b) (rst b), rst_idem, ← assoc, r2, assoc, r1]
  · rw [pair_snd, r3, assoc, ← assoc (rst a) (rst a), rst_idem, ← assoc, r2 b a, assoc, r1]

end CartRCat

namespace TreeCat

variable {C : Type u} [RCat.{u, v} C] [CartRCat C] [TreeCat C]

/-! ## Two induction axioms -/

/-- `e` is a restriction idempotent on `D` whose domain contains `lf` and is
closed under `st` and `fk`. -/
def ClosedIdem (e : Hom (D : C) D) : Prop :=
  rst e = e ∧ lf ≫ e = lf ∧ e ≫ st ≫ e = e ≫ st ∧
    pair (fst ≫ e) (snd ≫ e) ≫ fk ≫ e = pair (fst ≫ e) (snd ≫ e) ≫ fk

/-- **The induction axiom**: `D` has no proper subalgebra among the domains of
maps. Every restriction idempotent on `D` whose domain contains `lf` and is
closed under `st` and `fk` is the identity. -/
def Induction (C : Type u) [RCat.{u, v} C] [CartRCat C] [TreeCat C] : Prop :=
  ∀ e : Hom (D : C) D, ClosedIdem e → e = ide D

/-- `h : D ⇀ A` is a homomorphism from `(D, lf, st, fk)` to `(A, a0, a1, a2)`,
the equations read as equations of (partial) maps. -/
def IsAlgHom {A : C} (a0 : Hom one A) (a1 : Hom A A) (a2 : Hom (prod A A) A)
    (h : Hom (D : C) A) : Prop :=
  lf ≫ h = a0 ∧ st ≫ h = h ≫ a1 ∧ fk ≫ h = pair (fst ≫ h) (snd ≫ h) ≫ a2

/-- **The initial-algebra axiom**: homomorphisms out of `D` are unique, among
all maps, total or not. It implies `AlgUniqueTotal`; in a category of partial
maps it holds when there is no junk (`Par.algUnique_of_noJunk`). -/
def AlgUnique (C : Type u) [RCat.{u, v} C] [CartRCat C] [TreeCat C] : Prop :=
  ∀ (A : C) (a0 : Hom one A) (a1 : Hom A A) (a2 : Hom (prod A A) A) (h k : Hom (D : C) A),
    IsAlgHom a0 a1 a2 h → IsAlgHom a0 a1 a2 k → h = k

/-- The initial-algebra axiom restricted to total maps: the uniqueness half of
"`D` is an initial `1 + X + X × X`-algebra among total maps". -/
def AlgUniqueTotal (C : Type u) [RCat.{u, v} C] [CartRCat C] [TreeCat C] : Prop :=
  ∀ (A : C) (a0 : Hom one A) (a1 : Hom A A) (a2 : Hom (prod A A) A) (h k : Hom (D : C) A),
    Total h → Total k → IsAlgHom a0 a1 a2 h → IsAlgHom a0 a1 a2 k → h = k

theorem AlgUnique.total (h : AlgUnique C) : AlgUniqueTotal C :=
  fun A a0 a1 a2 f g _ _ hf hg => h A a0 a1 a2 f g hf hg

/-! ## Calculations in an arbitrary model -/

theorem arg_fst : (arg : Hom (D : C) (Env 1)) ≫ fst = ide D :=
  pair_fst_total _ (bang_total D)

theorem arg_total : Total (arg : Hom (D : C) (Env 1)) :=
  total_ide.pair (bang_total D)

/-- The injections of the coproduct `D × X`, at generalized elements. -/
theorem case_lf_gen {Z X Y : C} {q : Hom Z X} (hq : Total q) (b0 : Hom X Y)
    (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y) :
    pair (bang Z ≫ lf) q ≫ tcase b0 b1 b2 = q ≫ b0 := by
  have e : q ≫ pair (bang X ≫ lf) (ide X) = pair (bang Z ≫ lf) q := by
    rw [comp_pair, ← assoc, eq_bang (hq.comp (bang_total X)), comp_id]
  rw [← e, assoc, tcase_lf]

theorem case_st_gen {Z X Y : C} {q : Hom Z X} (hq : Total q) {p : Hom Z D} (hp : Total p)
    (b0 : Hom X Y) (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y) :
    pair (p ≫ st) q ≫ tcase b0 b1 b2 = pair p q ≫ b1 := by
  have e : pair p q ≫ pair (fst ≫ st) snd = pair (p ≫ st) q := by
    rw [comp_pair, pair_fst_total' _ hq, pair_snd_total _ hp]
  rw [← e, assoc, tcase_st]

theorem case_fk_gen {Z X Y : C} {q : Hom Z X} (hq : Total q) {p p' : Hom Z D}
    (hp : Total p) (hp' : Total p')
    (b0 : Hom X Y) (b1 : Hom (prod D X) Y) (b2 : Hom (prod D (prod D X)) Y) :
    pair (pair p p' ≫ fk) q ≫ tcase b0 b1 b2 = pair p' (pair p q) ≫ b2 := by
  have hpq : Total (pair p q) := hp.pair hq
  have e : pair p' (pair p q) ≫ pair (pair (snd ≫ fst) fst ≫ fk) (snd ≫ snd)
      = pair (pair p p' ≫ fk) q := by
    rw [comp_pair, ← assoc, comp_pair, pair_snd_total' _ hp', pair_fst_total _ hpq,
      pair_fst_total _ hq, pair_snd_total' _ hp', pair_snd_total _ hp]
  rw [← e, assoc, tcase_fk]

/-- **`lf`, `st`, `fk` are jointly epic.** Two maps out of `D` that agree after
each constructor are equal; this is the uniqueness half of the coproduct
`D × 1 ≅ 1 + D × 1 + D × (D × 1)`. -/
theorem eq_of_constructors {Y : C} {h k : Hom (D : C) Y} (h0 : lf ≫ h = lf ≫ k)
    (h1 : st ≫ h = st ≫ k) (h2 : fk ≫ h = fk ≫ k) : h = k := by
  have key : ∀ m : Hom (D : C) Y,
      (fst : Hom (prod D one) D) ≫ m = tcase (lf ≫ m) (fst ≫ st ≫ m)
        (pair (snd ≫ fst) fst ≫ fk ≫ m) := by
    intro m
    apply tcase_uniq
    · rw [← assoc, pair_fst_total _ total_ide, bang_one, id_comp]
    · rw [← assoc, pair_fst_total _ snd_total, assoc]
    · rw [← assoc, pair_fst_total _ (snd_total.comp snd_total), assoc]
  have e : (fst : Hom (prod D one) D) ≫ h = fst ≫ k := by
    rw [key h, key k, h0, h1, h2]
  calc h = (arg ≫ fst) ≫ h := by rw [arg_fst, id_comp]
    _ = (arg ≫ fst) ≫ k := by rw [assoc, e, ← assoc]
    _ = k := by rw [arg_fst, id_comp]

/-! ## The copy program in an arbitrary model -/

open Par in
/-- The body of `copy`, as a map `D ⇀ D`, at the three constructors. -/
theorem copy_body (φ : Nat → Hom (D : C) D) :
    lf ≫ (arg ≫ interp φ copyBody 1) = lf ∧
    st ≫ (arg ≫ interp φ copyBody 1) = φ 0 ≫ st ∧
    fk ≫ (arg ≫ interp φ copyBody 1) = pair (fst ≫ φ 0) (snd ≫ φ 0) ≫ fk := by
  have hM : arg ≫ interp φ copyBody 1 = pair (ide D) arg ≫
      tcase (bang _ ≫ lf) ((fst ≫ φ 0) ≫ st) (pair ((snd ≫ fst) ≫ φ 0) (fst ≫ φ 0) ≫ fk) := by
    show arg ≫ (pair fst (ide _) ≫ _) = _
    rw [← assoc, comp_pair, comp_id, arg_fst]
    rfl
  rw [hM]
  refine ⟨?_, ?_, ?_⟩
  · have hq : Total (lf ≫ (arg : Hom (D : C) (Env 1))) := lf_total.comp arg_total
    rw [← assoc, comp_pair, comp_id, case_leaf_pt hq]
    exact pt_leaf_eq hq
  · have hq : Total (st ≫ (arg : Hom (D : C) (Env 1))) := st_total.comp arg_total
    have e : st ≫ pair (ide D) (arg : Hom (D : C) (Env 1)) = pair (ide D ≫ st) (st ≫ arg) := by
      rw [comp_pair, comp_id, id_comp]
    rw [← assoc, e, case_st_gen hq total_ide, ← assoc, ← assoc, pair_fst_total _ hq, id_comp]
  · have hq : Total (fk ≫ (arg : Hom (D : C) (Env 1))) := fk_total.comp arg_total
    have e : fk ≫ pair (ide D) (arg : Hom (D : C) (Env 1)) = pair (pair fst snd ≫ fk) (fk ≫ arg) := by
      rw [comp_pair, comp_id, pair_fst_snd, id_comp]
    rw [← assoc, e, case_fk_gen hq fst_total snd_total, ← assoc, comp_pair, assoc,
      pair_snd_total' _ snd_total, pair_fst_total' _ hq, pair_fst_total' _ (fst_total.pair hq)]

open Par in
/-- **A family solves `copy` exactly when its function is an algebra
endomorphism of `(D, lf, st, fk)`**, in every model. -/
theorem copy_isSol_iff (φ : Nat → Hom (D : C) D) :
    IsSol copyProg φ ↔ IsAlgHom lf st fk (φ 0) := by
  obtain ⟨b0, b1, b2⟩ := copy_body φ
  constructor
  · intro h
    have e : φ 0 = arg ≫ interp φ copyBody 1 := h 0 _ rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [e, b0]
    · rw [e, b1, ← e]
    · rw [e, b2, ← e]
  · rintro ⟨h0, h1, h2⟩ f body hb
    match f, hb with
    | 0, hb =>
      cases hb
      exact eq_of_constructors (by rw [h0, b0]) (by rw [h1, b1]) (by rw [h2, b2])

theorem ide_isAlgHom : IsAlgHom lf st fk (ide (D : C)) := by
  refine ⟨comp_id _, by rw [comp_id, id_comp], ?_⟩
  rw [comp_id, comp_id, comp_id, pair_fst_snd, id_comp]

open Par in
/-- The least solution of `copy` is a restriction idempotent, below the identity. -/
theorem copy_leastSol_rst {φ : Nat → Hom (D : C) D} (hφ : IsLeastSol copyProg φ) :
    rst (φ 0) = φ 0 := by
  have h := hφ.2 (fun _ => ide D) ((copy_isSol_iff _).mpr ide_isAlgHom) 0
  have e : rst (φ 0) ≫ ide D = φ 0 := h
  rwa [comp_id] at e

theorem closedIdem_of_algHom {e : Hom (D : C) D} (hr : rst e = e) (he : IsAlgHom lf st fk e) :
    ClosedIdem e := by
  obtain ⟨h0, h1, h2⟩ := he
  have ee : e ≫ e = e := by
    have := rst_idem e
    rwa [hr] at this
  refine ⟨hr, h0, ?_, ?_⟩
  · rw [h1, ← assoc, ee]
  · have hm : pair (fst ≫ e) (snd ≫ e) ≫ pair (fst ≫ e) (snd ≫ e)
        = pair (fst ≫ e) (snd ≫ e) := by
      rw [comp_pair, ← assoc _ fst, ← assoc _ snd, pair_fst, pair_snd]
      simp only [assoc, ee]
      exact pair_rst_rst _ _
    rw [h2, ← assoc, hm]

open Par in
/-- **Under either induction axiom, `copy` is the identity**, in every model:
its least solution is the identity of `D`. -/
theorem copy_leastSol_eq_ide (hC : Induction C ∨ AlgUnique C) {φ : Nat → Hom (D : C) D}
    (hφ : IsLeastSol copyProg φ) : φ 0 = ide D := by
  have hh := (copy_isSol_iff φ).mp hφ.1
  rcases hC with hI | hA
  · exact hI _ (closedIdem_of_algHom (copy_leastSol_rst hφ) hh)
  · exact hA _ _ _ _ _ _ hh ide_isAlgHom

open Par in
/-- In every model the least solution of `id` is the identity. -/
theorem id_leastSol_eq_ide {ψ : Nat → Hom (D : C) D} (hψ : IsLeastSol idProg ψ) :
    ψ 0 = ide D :=
  (hψ.1 0 _ rfl).trans arg_fst

open Par in
/-- **The witness of `Par.tree_not_initial` disappears under induction.** In
every model satisfying `Induction` or `AlgUnique`, `copy` and `id` have the same
least solution, as they do in the tree model. -/
theorem copy_eq_id (hC : Induction C ∨ AlgUnique C) {φ ψ : Nat → Hom (D : C) D}
    (hφ : IsLeastSol copyProg φ) (hψ : IsLeastSol idProg ψ) : φ 0 = ψ 0 :=
  (copy_leastSol_eq_ide hC hφ).trans (id_leastSol_eq_ide hψ).symm

/-! ## Equational soundness and initiality of the tree model -/

/-- **The equations of the tree model hold in `C`**: whenever two well-formed
programs have equal least solutions at `f` and `g` in the tree model, their least
solutions in `C` are equal at `f` and `g` too. -/
def TreeSound (C : Type u) [RCat.{u, v} C] [CartRCat C] [TreeCat C] : Prop :=
  ∀ (P Q : List FO), WFP P → WFP Q → ∀ (f g : Nat) (φ ψ : Nat → Hom (D : Par.TreeMap) D),
    IsLeastSol P φ → IsLeastSol Q ψ → φ f = ψ g →
    ∀ φ' ψ' : Nat → Hom (D : C) D, IsLeastSol P φ' → IsLeastSol Q ψ' → φ' f = ψ' g

end TreeCat

namespace Par

open TreeCat

section Initial

variable {C : Type u} [RCat.{u, v} C] [CartRCat C] [TreeCat C]

/-- **There is at most one map from the tree model preserving least solutions**:
every map `D ⇀ D` of the tree model is a least solution (`tree_full`), and its
image is forced. -/
theorem leastSolMap_unique (F G : LeastSolMap TreeMap C) : F = G := by
  have e : F.map = G.map := by
    funext g
    obtain ⟨P, hP, h1⟩ := tree_full g
    obtain ⟨φ, hφ⟩ := tree_hasLeastSolutions P hP
    have := congrFun (IsLeastSol.unique (F.preserves P hP φ hφ) (G.preserves P hP φ hφ)) 1
    rwa [h1 φ hφ] at this
  cases F
  cases G
  cases e
  rfl

/-- A map from the tree model preserving least solutions makes the tree model's
equations hold. -/
theorem LeastSolMap.treeSound (F : LeastSolMap TreeMap C) : TreeSound C := by
  intro P Q hP hQ f g φ ψ hφ hψ e φ' ψ' hφ' hψ'
  have h1 := congrFun (IsLeastSol.unique hφ' (F.preserves P hP φ hφ)) f
  have h2 := congrFun (IsLeastSol.unique hψ' (F.preserves Q hQ ψ hψ)) g
  rw [h1, h2]
  exact congrArg F.map e

/-- **Initiality of the tree model is equational soundness.** In a model with
least solutions, a map from the tree model preserving least solutions exists
exactly when the tree model's equations between programs hold; by
`leastSolMap_unique` it is then unique. -/
theorem leastSolMap_iff (hC : HasLeastSolutions C) :
    Nonempty (LeastSolMap TreeMap C) ↔ TreeSound C := by
  refine ⟨fun ⟨F⟩ => F.treeSound, fun hS => ?_⟩
  have hfull := fun g => tree_full g
  refine ⟨{ map := fun g => (Classical.choose (hC _ (Classical.choose_spec (hfull g)).1)) 1,
            preserves := ?_ }⟩
  intro Q hQ ψ hψ
  obtain ⟨ψ', hψ'⟩ := hC Q hQ
  have e : (fun f => (Classical.choose (hC _ (Classical.choose_spec (hfull (ψ f))).1)) 1) = ψ' := by
    funext f
    have hP := (Classical.choose_spec (hfull (ψ f))).1
    have h1 := (Classical.choose_spec (hfull (ψ f))).2
    obtain ⟨φ, hφ⟩ := tree_hasLeastSolutions _ hP
    exact hS _ Q hP hQ 1 f φ ψ hφ hψ (h1 φ hφ) _ ψ' (Classical.choose_spec (hC _ hP)) hψ'
  rw [e]
  exact hψ'

end Initial

/-! ## Concrete models: categories of partial maps on a tree-shaped carrier -/

variable {K : Carrier} {T : Tracking K}

/-- The finite trees inside a carrier. -/
def emb (K : Carrier) : Tree → K.N
  | .leaf => K.lf
  | .stem t => K.st (emb K t)
  | .fork a b => K.fk (emb K a) (emb K b)

theorem emb_D : ∀ t : Tree, K.D (emb K t)
  | .leaf => K.D_lf
  | .stem t => K.D_st (emb_D t)
  | .fork a b => K.D_fk (emb_D a) (emb_D b)

theorem emb_inj : ∀ {t s : Tree}, emb K t = emb K s → t = s
  | .leaf, .leaf, _ => rfl
  | .leaf, .stem s, h => absurd h.symm (K.st_ne_lf (emb_D s))
  | .leaf, .fork _ _, h => absurd h (K.lf_ne_fk _ _)
  | .stem t, .leaf, h => absurd h (K.st_ne_lf (emb_D t))
  | .stem t, .stem s, h => by rw [emb_inj (K.st_inj (emb_D t) (emb_D s) h)]
  | .stem t, .fork _ _, h => absurd h (K.st_ne_fk _ _ (emb_D t))
  | .fork _ _, .leaf, h => absurd h.symm (K.lf_ne_fk _ _)
  | .fork _ _, .stem s, h => absurd h.symm (K.st_ne_fk _ _ (emb_D s))
  | .fork a b, .fork a' b', h => by
    obtain ⟨h1, h2⟩ := K.fk_inj h
    rw [emb_inj h1, emb_inj h2]

theorem emb_tree : ∀ t : Tree, emb treeK t = t
  | .leaf => rfl
  | .stem t => congrArg stem (emb_tree t)
  | .fork a b => by
    show fork (emb treeK a) (emb treeK b) = fork a b
    rw [emb_tree a, emb_tree b]

/-- **No junk**: every element of `D` is a finite tree. -/
def NoJunk (K : Carrier) : Prop := ∀ d, K.D d → ∃ t : Tree, emb K t = d

theorem noJunk_tree : NoJunk treeK := fun d _ => ⟨d, emb_tree d⟩

theorem emb_ne_om : ∀ t : Tree, emb ntK t ≠ NT.om
  | .leaf => by intro h; cases h
  | .stem t => fun h => emb_ne_om t (NT.eq_om_of_st h)
  | .fork _ _ => by intro h; cases h

/-- `om` is junk. -/
theorem nt_junk : ¬ NoJunk ntK := fun h => by
  obtain ⟨t, ht⟩ := h NT.om NT.Normal.om
  exact emb_ne_om t ht

/-! ### The two axioms in concrete models -/

/-- Homomorphisms out of `D` in a category of partial maps, as recursion
equations on graphs. -/
theorem isAlgHom_iff {A : Ob} {a0 : PMap T .one A} {a1 : PMap T A A}
    {a2 : PMap T (.prod A A) A} {h : PMap T .tree A} :
    IsAlgHom (C := Obj T) a0 a1 a2 h ↔
      (∀ r, h.rel K.lf r ↔ a0.rel K.lf r) ∧
      (∀ u r, K.D u → (h.rel (K.st u) r ↔ ∃ b, h.rel u b ∧ a1.rel b r)) ∧
      (∀ u v r, K.D u → K.D v →
        (h.rel (K.fk u v) r ↔ ∃ b b', h.rel u b ∧ h.rel v b' ∧ a2.rel (K.fk b b') r)) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun r => ?_, fun u r hu => ?_, fun u v r hu hv => ?_⟩
    · rw [← PMap.rel_congr h0]
      exact ⟨fun hr => ⟨_, ⟨rfl, rfl⟩, hr⟩, fun ⟨_, ⟨_, e⟩, hr⟩ => e ▸ hr⟩
    · refine Iff.trans ?_ (PMap.rel_congr h1 u r)
      exact ⟨fun hr => ⟨_, ⟨hu, rfl⟩, hr⟩, fun ⟨_, ⟨_, e⟩, hr⟩ => e ▸ hr⟩
    · have huv : (Ob.prod .tree .tree).Mem K (K.fk u v) := Ob.mem_prod.mpr ⟨hu, hv⟩
      have e := PMap.rel_congr h2 (K.fk u v) r
      constructor
      · intro hr
        obtain ⟨_, ⟨x, y, ⟨w, hw, hx⟩, ⟨w', hw', hy⟩, rfl⟩, hr'⟩ := e.mp ⟨_, ⟨huv, rfl⟩, hr⟩
        obtain ⟨_, _, rfl⟩ := rel_fst.mp hw
        obtain ⟨_, _, rfl⟩ := rel_snd.mp hw'
        exact ⟨x, y, hx, hy, hr'⟩
      · rintro ⟨x, y, hx, hy, hr⟩
        obtain ⟨_, ⟨_, rfl⟩, hr'⟩ := e.mpr ⟨_, ⟨x, y, ⟨u, rel_fst.mpr ⟨hu, hv, rfl⟩, hx⟩,
          ⟨v, rel_snd.mpr ⟨hu, hv, rfl⟩, hy⟩, rfl⟩, hr⟩
        exact hr'
  · rintro ⟨H0, H1, H2⟩
    refine ⟨PMap.ext fun a r => ?_, PMap.ext fun a r => ?_, PMap.ext fun p r => ?_⟩
    · constructor
      · rintro ⟨_, ⟨rfl, rfl⟩, hr⟩
        exact (H0 r).mp hr
      · intro hr
        have ha : a = K.lf := a0.dom hr
        subst ha
        exact ⟨_, ⟨rfl, rfl⟩, (H0 r).mpr hr⟩
    · constructor
      · rintro ⟨_, ⟨ha, rfl⟩, hr⟩
        exact (H1 a r ha).mp hr
      · rintro ⟨b, hb, hr⟩
        have ha : K.D a := h.dom hb
        exact ⟨_, ⟨ha, rfl⟩, (H1 a r ha).mpr ⟨b, hb, hr⟩⟩
    · constructor
      · rintro ⟨_, ⟨⟨u, v, rfl, hu, hv⟩, rfl⟩, hr⟩
        obtain ⟨x, y, hx, hy, hr'⟩ := (H2 u v r hu hv).mp hr
        exact ⟨_, ⟨x, y, ⟨u, rel_fst.mpr ⟨hu, hv, rfl⟩, hx⟩,
          ⟨v, rel_snd.mpr ⟨hu, hv, rfl⟩, hy⟩, rfl⟩, hr'⟩
      · rintro ⟨_, ⟨x, y, ⟨w, hw, hx⟩, ⟨w', hw', hy⟩, rfl⟩, hr⟩
        have hm := hw.1
        obtain ⟨u, v, rfl, hu, hv⟩ := hm
        obtain ⟨_, _, rfl⟩ := rel_fst.mp hw
        obtain ⟨_, _, rfl⟩ := rel_snd.mp hw'
        exact ⟨_, ⟨⟨_, _, rfl, hu, hv⟩, rfl⟩, (H2 _ _ r hu hv).mpr ⟨x, y, hx, hy, hr⟩⟩

/-- Without junk the initial-algebra axiom holds, for every tracking predicate. -/
theorem algUnique_of_noJunk (hK : NoJunk K) : AlgUnique (Obj T) := by
  intro A a0 a1 a2 h k hh hk
  obtain ⟨Hh0, Hh1, Hh2⟩ := isAlgHom_iff.mp hh
  obtain ⟨Hk0, Hk1, Hk2⟩ := isAlgHom_iff.mp hk
  have key : ∀ t r, h.rel (emb K t) r ↔ k.rel (emb K t) r := by
    intro t
    induction t with
    | leaf => exact fun r => (Hh0 r).trans (Hk0 r).symm
    | stem t ih =>
      intro r
      rw [show emb K (.stem t) = K.st (emb K t) from rfl, Hh1 _ r (emb_D t), Hk1 _ r (emb_D t)]
      exact ⟨fun ⟨b, hb, hr⟩ => ⟨b, (ih b).mp hb, hr⟩, fun ⟨b, hb, hr⟩ => ⟨b, (ih b).mpr hb, hr⟩⟩
    | fork a b iha ihb =>
      intro r
      rw [show emb K (.fork a b) = K.fk (emb K a) (emb K b) from rfl,
        Hh2 _ _ r (emb_D a) (emb_D b), Hk2 _ _ r (emb_D a) (emb_D b)]
      exact ⟨fun ⟨x, y, hx, hy, hr⟩ => ⟨x, y, (iha x).mp hx, (ihb y).mp hy, hr⟩,
        fun ⟨x, y, hx, hy, hr⟩ => ⟨x, y, (iha x).mpr hx, (ihb y).mpr hy, hr⟩⟩
  refine PMap.ext fun d r => ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨t, rfl⟩ := hK d (h.dom hr)
    exact (key t r).mp hr
  · obtain ⟨t, rfl⟩ := hK d (k.dom hr)
    exact (key t r).mpr hr

/-- Without junk the induction axiom holds, for every tracking predicate. -/
theorem induction_of_noJunk (hK : NoJunk K) : Induction (Obj T) := by
  rintro e ⟨hr, h0, h1, h2⟩
  -- `e` is a partial identity
  have pid : ∀ {a b}, e.rel a b → b = a ∧ e.rel a a := by
    intro a b hab
    obtain ⟨_, rfl, _⟩ := (PMap.rel_congr hr a b).mpr hab
    exact ⟨rfl, hab⟩
  have key : ∀ t, e.rel (emb K t) (emb K t) := by
    intro t
    induction t with
    | leaf =>
      obtain ⟨_, ⟨_, rfl⟩, he⟩ := (PMap.rel_congr h0 K.lf K.lf).mpr ⟨rfl, rfl⟩
      exact he
    | stem t ih =>
      have hst : (RCat.comp (C := Obj T) e PMap.st).rel (emb K t) (K.st (emb K t)) :=
        ⟨_, ih, emb_D t, rfl⟩
      obtain ⟨_, he, _, ⟨_, rfl⟩, he'⟩ := (PMap.rel_congr h1 _ _).mpr hst
      obtain ⟨rfl, _⟩ := pid he
      exact (pid he').2
    | fork a b iha ihb =>
      have hab : (Ob.prod .tree .tree).Mem K (K.fk (emb K a) (emb K b)) :=
        Ob.mem_prod.mpr ⟨emb_D a, emb_D b⟩
      have hp : (RCat.comp (C := Obj T) (CartRCat.pair (C := Obj T)
          (RCat.comp (C := Obj T) CartRCat.fst e) (RCat.comp (C := Obj T) CartRCat.snd e))
          PMap.fk).rel (K.fk (emb K a) (emb K b)) (K.fk (emb K a) (emb K b)) :=
        ⟨_, ⟨_, _, ⟨_, rel_fst.mpr ⟨emb_D a, emb_D b, rfl⟩, iha⟩,
          ⟨_, rel_snd.mpr ⟨emb_D a, emb_D b, rfl⟩, ihb⟩, rfl⟩, hab, rfl⟩
      obtain ⟨_, _, _, _, he⟩ := (PMap.rel_congr h2 _ _).mpr hp
      obtain ⟨rfl, _⟩ := pid he
      exact (pid he).2
  refine PMap.ext fun d r => ⟨fun hdr => ?_, fun hdr => ?_⟩
  · obtain ⟨rfl, _⟩ := pid hdr
    exact ⟨e.dom hdr, rfl⟩
  · obtain ⟨hd, rfl⟩ := hdr
    obtain ⟨t, rfl⟩ := hK _ hd
    exact key t

/-- **The tree model satisfies the induction axiom.** By `induction_of_noJunk`
and `noJunk_tree` so does every category of partial maps on finite trees,
whatever maps it admits. -/
theorem tree_induction : Induction TreeMap := induction_of_noJunk noJunk_tree

/-- **The tree model satisfies the initial-algebra axiom**, for all maps. -/
theorem tree_algUnique : AlgUnique TreeMap := algUnique_of_noJunk noJunk_tree

/-- The hypotheses of `TreeCat.copy_eq_id` are satisfiable: the tree model has
both axioms and all least solutions. -/
example : Induction TreeMap ∧ AlgUnique TreeMap ∧ HasLeastSolutions TreeMap :=
  ⟨tree_induction, tree_algUnique, tree_hasLeastSolutions⟩

/-- **The non-standard model fails the induction axiom**: otherwise `copy`
would be the identity there, against `nt_copy_ne_id`. -/
theorem nt_not_induction : ¬ Induction NTMap := fun h => by
  obtain ⟨φ, hφ⟩ := nt_hasLeastSolutions copyProg copyProg_wf
  obtain ⟨ψ, hψ⟩ := nt_hasLeastSolutions idProg idProg_wf
  exact nt_copy_ne_id hφ hψ (copy_eq_id (.inl h) hφ hψ)

/-- **The non-standard model fails the initial-algebra axiom**, for the same
reason. -/
theorem nt_not_algUnique : ¬ AlgUnique NTMap := fun h => by
  obtain ⟨φ, hφ⟩ := nt_hasLeastSolutions copyProg copyProg_wf
  obtain ⟨ψ, hψ⟩ := nt_hasLeastSolutions idProg idProg_wf
  exact nt_copy_ne_id hφ hψ (copy_eq_id (.inr h) hφ hψ)

/-! ### Even the total form fails in the non-standard model -/

/-- Forget stems, and put `c` in place of `om`. -/
def NT.flat (c : NT) : NT → NT
  | .leaf => .leaf
  | .om => c
  | .stem t => flat c t
  | .fork a b => .fork (flat c a) (flat c b)

theorem NT.normal_flat {c : NT} (hc : NT.Normal c) : ∀ t, NT.Normal (NT.flat c t)
  | .leaf => .leaf
  | .om => hc
  | .stem t => NT.normal_flat hc t
  | .fork a b => .fork (NT.normal_flat hc a) (NT.normal_flat hc b)

theorem NT.flat_st (c t : NT) : NT.flat c (NT.st t) = NT.flat c t := by
  cases t <;> rfl

/-- `flat c` as a total map of the non-standard model. -/
def flatMap (c : NT) (hc : NT.Normal c) : PMap (Tracking.all ntK) .tree .tree where
  rel a b := NT.Normal a ∧ b = NT.flat c a
  dom h := h.1
  cod h := h.2 ▸ NT.normal_flat hc _
  fn h h' := h.2.trans h'.2.symm
  trk := trivial

theorem flatMap_total (c : NT) (hc : NT.Normal c) : Total (C := NTMap) (flatMap c hc) :=
  total_iff.mpr fun _ ha => ⟨_, ha, rfl⟩

/-- `flat c` is a homomorphism to the algebra `(D, lf, id, fk)`, whatever `c`:
the equation at `om = st om` reads `flat c om = flat c om`. -/
theorem flatMap_isAlgHom (c : NT) (hc : NT.Normal c) :
    IsAlgHom (C := NTMap) PMap.lf (RCat.ide (C := NTMap) .tree) PMap.fk (flatMap c hc) := by
  refine isAlgHom_iff.mpr ⟨fun r => ?_, fun u r hu => ?_, fun u v r hu hv => ?_⟩
  · exact ⟨fun ⟨_, h⟩ => ⟨rfl, h⟩, fun ⟨_, h⟩ => ⟨.leaf, h⟩⟩
  · constructor
    · rintro ⟨_, rfl⟩
      exact ⟨_, ⟨hu, rfl⟩, NT.normal_flat hc _, NT.flat_st c u⟩
    · rintro ⟨b, ⟨_, rfl⟩, _, rfl⟩
      exact ⟨NT.normal_st hu, (NT.flat_st c u).symm⟩
  · constructor
    · rintro ⟨_, rfl⟩
      exact ⟨_, _, ⟨hu, rfl⟩, ⟨hv, rfl⟩,
        Ob.mem_prod.mpr ⟨NT.normal_flat hc u, NT.normal_flat hc v⟩, rfl⟩
    · rintro ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩
      exact ⟨.fork hu hv, rfl⟩

/-- **The total-map form of the initial-algebra axiom fails in the non-standard
model**: `flat leaf` and `flat (fork leaf leaf)` are distinct total
homomorphisms to the same algebra `(D, lf, id, fk)`, whose maps are total too. -/
theorem nt_not_algUniqueTotal : ¬ AlgUniqueTotal NTMap := fun h => by
  have e := h _ _ _ _ _ _ (flatMap_total _ .leaf) (flatMap_total _ (.fork .leaf .leaf))
    (flatMap_isAlgHom _ .leaf) (flatMap_isAlgHom _ (.fork .leaf .leaf))
  have h1 : (flatMap NT.leaf .leaf).rel NT.om NT.leaf := ⟨.om, rfl⟩
  rw [e] at h1
  cases h1.2

/-! ### Runs over a carrier and runs over finite trees -/

theorem runC_emb {P : List FO} {env : List Tree} {e : FO} {r : Tree} (h : Run P env e r) :
    RunC K P (env.map (emb K)) e (emb K r) := by
  induction h with
  | var hv => exact .var (by rw [List.getElem?_map, hv]; rfl)
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | @caseStem _ _ _ _ _ u _ _ _ ih ih1 => exact .caseStem ih (emb_D u) ih1
  | @caseFork _ _ _ _ _ u v _ _ _ ih ih2 => exact .caseFork ih (emb_D u) (emb_D v) ih2
  | call _ hP _ ih ihb => exact .call ih hP ihb

/-- Runs from finite trees stay among finite trees, and are runs over trees. -/
theorem run_of_runC {P : List FO} {env' : List K.N} {e : FO} {r' : K.N}
    (h : RunC K P env' e r') :
    ∀ env : List Tree, env' = env.map (emb K) → ∃ r, r' = emb K r ∧ Run P env e r := by
  induction h with
  | @var _ i t hv =>
    intro env henv
    subst henv
    rw [List.getElem?_map] at hv
    cases hx : env[i]? with
    | none => rw [hx] at hv; cases hv
    | some a =>
      rw [hx] at hv
      exact ⟨a, (Option.some.inj hv).symm, .var hx⟩
  | leaf => exact fun env _ => ⟨.leaf, rfl, .leaf⟩
  | stem _ ih =>
    intro env henv
    obtain ⟨r, rfl, hr⟩ := ih env henv
    exact ⟨.stem r, rfl, .stem hr⟩
  | fork _ _ ih1 ih2 =>
    intro env henv
    obtain ⟨r1, rfl, h1⟩ := ih1 env henv
    obtain ⟨r2, rfl, h2⟩ := ih2 env henv
    exact ⟨.fork r1 r2, rfl, .fork h1 h2⟩
  | caseLeaf _ _ ih ih0 =>
    intro env henv
    obtain ⟨r0, e0, h0⟩ := ih env henv
    cases emb_inj (K := K) (t := .leaf) e0
    obtain ⟨r, rfl, hr⟩ := ih0 env henv
    exact ⟨r, rfl, .caseLeaf h0 hr⟩
  | @caseStem _ _ _ _ _ u _ _ hu _ ih ih1 =>
    intro env henv
    obtain ⟨r0, e0, h0⟩ := ih env henv
    cases r0 with
    | leaf => exact absurd e0 (K.st_ne_lf hu)
    | fork _ _ => exact absurd e0 (K.st_ne_fk _ _ hu)
    | stem t =>
      have e1 : u = emb K t := K.st_inj hu (emb_D t) e0
      obtain ⟨r, rfl, hr⟩ := ih1 (t :: env) (by rw [henv, e1]; rfl)
      exact ⟨r, rfl, .caseStem h0 hr⟩
  | @caseFork _ _ _ _ _ u v _ _ hu hv _ ih ih2 =>
    intro env henv
    obtain ⟨r0, e0, h0⟩ := ih env henv
    cases r0 with
    | leaf => exact absurd e0.symm (K.lf_ne_fk _ _)
    | stem t => exact absurd e0.symm (K.st_ne_fk _ _ (emb_D t))
    | fork a b =>
      obtain ⟨e1, e2⟩ := K.fk_inj e0
      obtain ⟨r, rfl, hr⟩ := ih2 (b :: a :: env) (by rw [henv, e1, e2]; rfl)
      exact ⟨r, rfl, .caseFork h0 hr⟩
  | call _ hP _ ih ihb =>
    intro env henv
    obtain ⟨a, rfl, ha⟩ := ih env henv
    obtain ⟨r, rfl, hr⟩ := ihb [a] rfl
    exact ⟨r, rfl, .call ha hP hr⟩

/-- The run graph of a program at a finite tree is its run graph over trees. -/
theorem runRel_emb {P : List FO} {f : Nat} {a : Tree} {r' : K.N} :
    runRel K P f (emb K a) r' ↔
      ∃ r, r' = emb K r ∧ ∃ body, P[f]? = some body ∧ Run P [a] body r := by
  constructor
  · rintro ⟨_, body, hb, hrun⟩
    obtain ⟨r, rfl, hr⟩ := run_of_runC hrun [a] rfl
    exact ⟨r, rfl, body, hb, hr⟩
  · rintro ⟨r, rfl, body, hb, hr⟩
    exact ⟨emb_D a, body, hb, runC_emb hr⟩

/-- A run of `copy` starts from a finite tree. -/
theorem copy_gen_aux {env : List K.N} {e : FO} {r : K.N} (h : RunC K copyProg env e r) :
    (e = copyBody → ∀ d, env[0]? = some d → ∃ t, emb K t = d) ∧
    (∀ i, e = .call 0 (.var i) → ∀ d, env[i]? = some d → ∃ t, emb K t = d) ∧
    (e = .stem (.call 0 (.var 0)) → ∀ d, env[0]? = some d → ∃ t, emb K t = d) ∧
    (e = .fork (.call 0 (.var 1)) (.call 0 (.var 0)) → ∀ u v, env[1]? = some u →
      env[0]? = some v → (∃ t, emb K t = u) ∧ ∃ t, emb K t = v) := by
  induction h with
  | var _ => exact ⟨nofun, fun _ => nofun, nofun, nofun⟩
  | leaf => exact ⟨nofun, fun _ => nofun, nofun, nofun⟩
  | stem _ ih =>
    refine ⟨nofun, fun _ => nofun, fun he d hd => ?_, nofun⟩
    cases he
    exact ih.2.1 0 rfl d hd
  | fork _ _ ih1 ih2 =>
    refine ⟨nofun, fun _ => nofun, nofun, fun he u v hu hv => ?_⟩
    cases he
    exact ⟨ih1.2.1 1 rfl u hu, ih2.2.1 0 rfl v hv⟩
  | caseLeaf hs _ _ _ =>
    refine ⟨fun he d hd => ?_, fun _ => nofun, nofun, nofun⟩
    cases he
    cases hs with
    | var hv =>
      rw [hd] at hv
      cases hv
      exact ⟨.leaf, rfl⟩
  | caseStem hs _ _ _ ih1 =>
    refine ⟨fun he d hd => ?_, fun _ => nofun, nofun, nofun⟩
    cases he
    cases hs with
    | var hv =>
      rw [hd] at hv
      cases hv
      obtain ⟨t, ht⟩ := ih1.2.2.1 rfl _ rfl
      exact ⟨.stem t, by rw [← ht]; rfl⟩
  | caseFork hs _ _ _ _ ih2 =>
    refine ⟨fun he d hd => ?_, fun _ => nofun, nofun, nofun⟩
    cases he
    cases hs with
    | var hv =>
      rw [hd] at hv
      cases hv
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih2.2.2.2 rfl _ _ rfl rfl
      exact ⟨.fork a b, by rw [← ha, ← hb]; rfl⟩
  | call ha hP _ _ ihb =>
    refine ⟨nofun, fun i he d hd => ?_, nofun, nofun⟩
    cases he
    cases ha with
    | var hv =>
      rw [hd] at hv
      cases hv
      cases hP
      exact ihb.1 rfl _ rfl

/-- If `copy` is the identity in a concrete model, there is no junk. -/
theorem noJunk_of_copy (htrk : ∀ f, T.Trk .tree (runRel K copyProg f))
    (h : ∀ φ : Nat → PMap T .tree .tree, IsLeastSol (C := Obj T) copyProg φ →
      φ 0 = RCat.ide (C := Obj T) .tree) : NoJunk K := by
  intro d hd
  have e := h _ (runSol_isLeastSol copyProg_wf htrk)
  have hdd : (runSol copyProg htrk 0).rel d d := by
    rw [e]
    exact ⟨hd, rfl⟩
  obtain ⟨_, body, hb, hrun⟩ := hdd
  cases hb
  exact (copy_gen_aux hrun).1 rfl d rfl

/-! ### Initiality among concrete models -/

/-- **Without junk, the tree model's equations hold** in every category of
partial maps that admits the run graphs. -/
theorem treeSound_of_noJunk (htrk : ∀ P : List FO, WFP P → ∀ f, T.Trk .tree (runRel K P f))
    (hK : NoJunk K) : TreeSound (Obj T) := by
  intro P Q hP hQ f g φ ψ hφ hψ e φ' ψ' hφ' hψ'
  have tr : ∀ {P Q : List FO} (hP : WFP P) (hQ : WFP Q) {f g : Nat}
      {φ' ψ' : Nat → PMap T .tree .tree},
      (∀ a r, (∃ body, P[f]? = some body ∧ Run P [a] body r) →
        ∃ body, Q[g]? = some body ∧ Run Q [a] body r) →
      IsLeastSol (C := Obj T) P φ' → IsLeastSol (C := Obj T) Q ψ' →
      ∀ x r', (φ' f).rel x r' → (ψ' g).rel x r' := by
    intro P Q hP hQ f g φ' ψ' himp hφ' hψ' x r' hx
    rw [IsLeastSol.rel_iff hP (htrk P hP) hφ'] at hx
    rw [IsLeastSol.rel_iff hQ (htrk Q hQ) hψ']
    obtain ⟨a, rfl⟩ := hK x hx.1
    obtain ⟨r, rfl, hr⟩ := runRel_emb.mp hx
    exact runRel_emb.mpr ⟨r, rfl, himp a r hr⟩
  have hiff : ∀ a r, (∃ body, P[f]? = some body ∧ Run P [a] body r) ↔
      ∃ body, Q[g]? = some body ∧ Run Q [a] body r := fun a r => by
    rw [← tree_leastSol_iff hP hφ, ← tree_leastSol_iff hQ hψ, e]
  exact PMap.ext fun x r' =>
    ⟨tr hP hQ (fun a r => (hiff a r).mp) hφ' hψ' x r',
     tr hQ hP (fun a r => (hiff a r).mpr) hψ' hφ' x r'⟩

/-- **Every concrete model's equations hold in the tree model.** In a category of
partial maps that admits the run graphs, junk or not, two programs with equal
least solutions have equal least solutions in the tree model. -/
theorem tree_eq_of_eq (htrk : ∀ P : List FO, WFP P → ∀ f, T.Trk .tree (runRel K P f))
    {P Q : List FO} (hP : WFP P) (hQ : WFP Q) {f g : Nat}
    {φ ψ : Nat → PMap treeT .tree .tree} (hφ : IsLeastSol (C := TreeMap) P φ)
    (hψ : IsLeastSol (C := TreeMap) Q ψ) {φ' ψ' : Nat → PMap T .tree .tree}
    (hφ' : IsLeastSol (C := Obj T) P φ') (hψ' : IsLeastSol (C := Obj T) Q ψ')
    (e : φ' f = ψ' g) : φ f = ψ g := by
  refine PMap.ext fun a r => ?_
  rw [tree_leastSol_iff hP hφ, tree_leastSol_iff hQ hψ]
  have h := PMap.rel_congr e (emb K a) (emb K r)
  rw [IsLeastSol.rel_iff hP (htrk P hP) hφ', IsLeastSol.rel_iff hQ (htrk Q hQ) hψ',
    runRel_emb, runRel_emb] at h
  constructor
  · intro hr
    obtain ⟨r', e', hr'⟩ := h.mp ⟨r, rfl, hr⟩
    cases emb_inj e'
    exact hr'
  · intro hr
    obtain ⟨r', e', hr'⟩ := h.mpr ⟨r, rfl, hr⟩
    cases emb_inj e'
    exact hr'

/-- **Initiality among concrete models.** For a category of partial maps on a
tree-shaped carrier that admits the run graphs of well-formed programs, each of
the following is equivalent to the absence of junk: the induction axiom, the
initial-algebra axiom, the tree model's equations, and the existence of a map
from the tree model preserving least solutions (unique by
`leastSolMap_unique`). -/
theorem concrete_initial_iff
    (htrk : ∀ P : List FO, WFP P → ∀ f, T.Trk .tree (runRel K P f)) :
    (Induction (Obj T) ↔ NoJunk K) ∧ (AlgUnique (Obj T) ↔ NoJunk K) ∧
      (TreeSound (Obj T) ↔ NoJunk K) ∧
      (Nonempty (LeastSolMap TreeMap (Obj T)) ↔ NoJunk K) := by
  have hcopy := noJunk_of_copy (T := T) (htrk copyProg copyProg_wf)
  have hS : TreeSound (Obj T) → NoJunk K := fun h => hcopy fun φ hφ => by
    obtain ⟨φt, hφt⟩ := tree_hasLeastSolutions copyProg copyProg_wf
    obtain ⟨ψt, hψt⟩ := tree_hasLeastSolutions idProg idProg_wf
    obtain ⟨ψ, hψ⟩ := hasLeastSolutions (fun P hP => htrk P hP) idProg idProg_wf
    rw [h _ _ copyProg_wf idProg_wf 0 0 φt ψt hφt hψt (tree_copy_eq_id hφt hψt) φ ψ hφ hψ]
    exact id_leastSol_eq_ide hψ
  have hL := leastSolMap_iff (C := Obj T) (hasLeastSolutions fun P hP => htrk P hP)
  refine ⟨⟨fun h => hcopy fun φ hφ => copy_leastSol_eq_ide (.inl h) hφ, induction_of_noJunk⟩,
    ⟨fun h => hcopy fun φ hφ => copy_leastSol_eq_ide (.inr h) hφ, algUnique_of_noJunk⟩,
    ⟨hS, treeSound_of_noJunk htrk⟩, ?_⟩
  rw [hL]
  exact ⟨hS, treeSound_of_noJunk htrk⟩

/-- The non-standard model does not have the tree model's equations. -/
theorem nt_not_treeSound : ¬ TreeSound NTMap := fun h =>
  nt_junk (((concrete_initial_iff (T := Tracking.all ntK) fun _ _ _ => trivial).2.2.1).mp h)

end Par

end Restriction
end TreeCalculus

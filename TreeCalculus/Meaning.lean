import TreeCalculus.Algebra

namespace TreeCalculus

universe u v

/-! ## Values inside the term calculus; consistency; the term model -/

namespace Tm
variable {α : Type u}

/-- A term is normal when parallel reduction cannot change it. -/
def Normal (t : Tm α) : Prop := ∀ s, Par t s → s = t

theorem Normal.red {t s : Tm α} (hn : Normal t) (h : Red t s) : s = t := by
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact hn _ hp

/-- Substitution of terms for variables. -/
def subst {β : Type v} (σ : α → Tm β) : Tm α → Tm β
  | L => L
  | V x => σ x
  | f ∙ a => subst σ f ∙ subst σ a

/-- **Substitutivity.** Parallel reduction is stable under substitution: what a
program does to a variable without inspecting it, it does to every term. -/
theorem Par.subst {β : Type v} (σ : α → Tm β) {a b : Tm α} (h : Par a b) :
    Par (Tm.subst σ a) (Tm.subst σ b) := by
  induction h with
  | leaf => exact .leaf
  | var x => exact Par.refl _
  | app _ _ ihf iha => exact .app ihf iha
  | k z _ ih => exact .k _ ih
  | s _ _ _ ihx ihy ihz => exact .s ihx ihy ihz
  | tl x y _ ih => exact .tl _ _ ih
  | ts w y _ _ ihx ihu => exact .ts _ _ ihx ihu
  | tf w x _ _ _ ihy ihu ihv => exact .tf _ _ ihy ihu ihv

theorem Red.subst {β : Type v} (σ : α → Tm β) {a b : Tm α} (h : Red a b) :
    Red (Tm.subst σ a) (Tm.subst σ b) := by
  induction h with
  | refl => exact .refl _
  | tail _ hp ih => exact .tail ih (hp.subst σ)

theorem Conv.subst {β : Type v} (σ : α → Tm β) {a b : Tm α} (h : Conv a b) :
    Conv (Tm.subst σ a) (Tm.subst σ b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | k y z => exact .k _ _
  | s x y z => exact .s _ _ _
  | tl w x y => exact .tl _ _ _
  | ts w x y u => exact .ts _ _ _ _
  | tf w x y u v => exact .tf _ _ _ _ _

/-- **Triage is stuck on a variable.** A triage applied to a variable can only
reduce inside its three branches; it never fires. -/
theorem par_triage_var {w x y t : Tm α} {n : α}
    (h : Par (L ∙ (L ∙ w ∙ x) ∙ y ∙ V n) t) :
    ∃ w' x' y', t = L ∙ (L ∙ w' ∙ x') ∙ y' ∙ V n ∧ Par w w' ∧ Par x x' ∧ Par y y' := by
  cases h with
  | app hf ha =>
    cases par_V ha
    obtain ⟨p, y', rfl, hp, hy⟩ := par_L2 hf
    obtain ⟨w', x', rfl, hw, hx⟩ := par_L2 hp
    exact ⟨w', x', y', rfl, hw, hx, hy⟩

theorem red_V {n : α} {t : Tm α} (h : Red (V n) t) : t = V n :=
  Normal.red (fun _ hp => par_V hp) h

theorem red_L1 {a t : Tm α} (h : Red (L ∙ a) t) : ∃ a', t = L ∙ a' ∧ Red a a' := by
  induction h with
  | refl => exact ⟨a, rfl, .refl a⟩
  | tail _ hp ih =>
    obtain ⟨a', rfl, ha⟩ := ih
    obtain ⟨a'', rfl, ha'⟩ := par_L1 hp
    exact ⟨a'', rfl, .tail ha ha'⟩

theorem red_L2 {a b t : Tm α} (h : Red (L ∙ a ∙ b) t) :
    ∃ a' b', t = L ∙ a' ∙ b' ∧ Red a a' ∧ Red b b' := by
  induction h with
  | refl => exact ⟨a, b, rfl, .refl a, .refl b⟩
  | tail _ hp ih =>
    obtain ⟨a', b', rfl, ha, hb⟩ := ih
    obtain ⟨a'', b'', rfl, ha', hb'⟩ := par_L2 hp
    exact ⟨a'', b'', rfl, .tail ha ha', .tail hb hb'⟩

end Tm

namespace Tree
open Tm
variable {α : Type u}

/-- A tree, read as a term. -/
def toTm : Tree → Tm α
  | leaf => L
  | stem t => L ∙ toTm t
  | fork t s => L ∙ toTm t ∙ toTm s

/-- Trees are normal forms. -/
theorem toTm_normal : ∀ t : Tree, Normal (toTm t : Tm α)
  | leaf => fun _ h => par_L h
  | stem t => fun _ h => by
    obtain ⟨a', rfl, ha⟩ := par_L1 h
    rw [toTm_normal t _ ha]; rfl
  | fork t r => fun _ h => by
    obtain ⟨a', b', rfl, ha, hb⟩ := par_L2 h
    rw [toTm_normal t _ ha, toTm_normal r _ hb]; rfl

theorem toTm_injective : ∀ t s : Tree, (toTm t : Tm α) = toTm s → t = s
  | leaf, leaf, _ => rfl
  | leaf, stem _, h => by cases h
  | leaf, fork _ _, h => by cases h
  | stem _, leaf, h => by cases h
  | stem t, stem s, h => by
    injection h with _ h2
    rw [toTm_injective t s h2]
  | stem t, fork s r, h => by
    injection h with h1 _
    cases h1
  | fork _ _, leaf, h => by cases h
  | fork t r, stem s, h => by
    injection h with h1 _
    cases h1
  | fork t r, fork s q, h => by
    injection h with h1 h2
    injection h1 with _ h3
    rw [toTm_injective t s h3, toTm_injective r q h2]

/-- **Distinct trees are never convertible.** -/
theorem conv_toTm {t s : Tree} (h : Conv (toTm t : Tm α) (toTm s)) : t = s := by
  obtain ⟨c, h1, h2⟩ := church_rosser h
  have e1 := (toTm_normal t).red h1
  have e2 := (toTm_normal s).red h2
  exact toTm_injective t s (e1.symm.trans e2)

/-- Evaluation on trees is simulated by reduction on terms. -/
theorem Eval.red {a b c : Tree} (h : Eval a b c) :
    Red (toTm a ∙ toTm b : Tm α) (toTm c) := by
  induction h with
  | leaf z => exact .refl _
  | stem u z => exact .refl _
  | k y z => exact .single (.k _ (Par.refl _))
  | s _ _ _ ih1 ih2 ih3 =>
    exact (Red.single (.s (Par.refl _) (Par.refl _) (Par.refl _))).trans
      ((Red.app ih1 ih2).trans ih3)
  | tleaf w x y => exact .single (.tl _ _ (Par.refl _))
  | tstem _ ih => exact (Red.single (.ts _ _ (Par.refl _) (Par.refl _))).trans ih
  | tfork _ _ ih1 ih2 =>
    exact (Red.single (.tf _ _ (Par.refl _) (Par.refl _) (Par.refl _))).trans
      ((Red.app ih1 (.refl _)).trans ih2)

end Tree

namespace Tm
variable {α : Type u}

/-- **Consistency.** The equational theory does not prove `△ = △ △`. -/
theorem consistent : ¬ Conv (L : Tm α) (L ∙ L) :=
  fun h => by cases Tree.conv_toTm (t := .leaf) (s := .stem .leaf) h

/-! ### Quotient algebras -/

/-- A tree theory: an equivalence on terms that is compatible with application
and contains convertibility. -/
structure Theory (α : Type u) where
  rel : Tm α → Tm α → Prop
  refl : ∀ t, rel t t
  symm : ∀ {a b}, rel a b → rel b a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  app : ∀ {f f' a a'}, rel f f' → rel a a' → rel (f ∙ a) (f' ∙ a')
  conv : ∀ {a b}, Conv a b → rel a b

/-- The least theory: convertibility itself. -/
def convTheory (α : Type u) : Theory α where
  rel := Conv
  refl := Conv.refl
  symm := Conv.symm
  trans := Conv.trans
  app := Conv.app
  conv := id

/-- The setoid of a theory. -/
def Theory.setoid (T : Theory α) : Setoid (Tm α) :=
  ⟨T.rel, ⟨T.refl, T.symm, T.trans⟩⟩

/-- Terms modulo a theory. -/
def Theory.Model (T : Theory α) : Type u := Quotient T.setoid

/-- The class of a term. -/
def Theory.cls (T : Theory α) (t : Tm α) : T.Model := Quotient.mk T.setoid t

/-- Terms modulo any theory form a tree algebra. -/
instance Theory.treeAlgebra (T : Theory α) : TreeAlgebra T.Model where
  node := T.cls L
  app := Quotient.lift₂ (s₁ := T.setoid) (s₂ := T.setoid) (fun f a => T.cls (f ∙ a))
    (fun _ _ _ _ h1 h2 => Quotient.sound (s := T.setoid) (T.app h1 h2))
  ruleK := by
    intro y z
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact Quotient.sound (s := T.setoid) (T.conv (.k _ _))
  ruleS := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact Quotient.sound (s := T.setoid) (T.conv (.s _ _ _))
  ruleLeaf := by
    intro w x y
    induction w using Quotient.ind
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact Quotient.sound (s := T.setoid) (T.conv (.tl _ _ _))
  ruleStem := by
    intro w x y u
    induction w using Quotient.ind
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction u using Quotient.ind
    exact Quotient.sound (s := T.setoid) (T.conv (.ts _ _ _ _))
  ruleFork := by
    intro w x y u v
    induction w using Quotient.ind
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction u using Quotient.ind
    induction v using Quotient.ind
    exact Quotient.sound (s := T.setoid) (T.conv (.tf _ _ _ _ _))

open TreeAlgebra in
theorem Theory.cls_app (T : Theory α) (f a : Tm α) :
    T.cls (f ∙ a) = T.cls f ⬝ T.cls a := rfl

theorem Theory.cls_eq (T : Theory α) {a b : Tm α} : T.cls a = T.cls b ↔ T.rel a b :=
  ⟨fun h => Quotient.exact (s := T.setoid) h, fun h => Quotient.sound (s := T.setoid) h⟩

/-- The term model: terms modulo convertibility. With `α = Empty` this is the
closed term model; in general it is the free tree algebra on `α`. -/
abbrev TermModel (α : Type u) : Type u := (convTheory α).Model

open TreeAlgebra in
/-- **A nontrivial tree algebra exists.** -/
theorem termModel_nontrivial : IsNontrivial (TermModel α) :=
  ⟨(convTheory α).cls L, (convTheory α).cls (L ∙ L),
    fun h => consistent ((convTheory α).cls_eq.mp h)⟩

open TreeAlgebra in
/-- In the term model, a variable is neither a leaf, a stem nor a fork: it is a
generic element, and it lives outside the three shapes. -/
theorem var_not_factorable (n : α) :
    ¬ Factorable ((convTheory α).cls (V n)) := by
  rintro (h | ⟨u, h⟩ | ⟨u, v, h⟩)
  · obtain ⟨c, h1, h2⟩ := church_rosser ((convTheory α).cls_eq.mp h)
    have e1 := red_V h1
    have e2 := Normal.red (fun _ hp => par_L hp) h2
    rw [e1] at e2; cases e2
  · induction u using Quotient.ind with | _ u =>
    obtain ⟨c, h1, h2⟩ := church_rosser ((convTheory α).cls_eq.mp h)
    have e1 := red_V h1
    obtain ⟨a', e2, _⟩ := red_L1 h2
    rw [e1] at e2; cases e2
  · induction u using Quotient.ind with | _ u =>
    induction v using Quotient.ind with | _ v =>
    obtain ⟨c, h1, h2⟩ := church_rosser ((convTheory α).cls_eq.mp h)
    have e1 := red_V h1
    obtain ⟨a', b', e2, _, _⟩ := red_L2 h2
    rw [e1] at e2; cases e2

end Tm


/-! ## Lazy trees by finite approximation: adequacy and the canonical theory

The lazy-tree model solves `D ≅ (1 + D + D × D)⊥` and takes application to be
the least fixed point of the five rules. We do not build `D` as a completed
object. We work with its finite approximants, which is enough to state and
prove adequacy and maximality. -/

/-- Partial trees: finite approximations to lazy trees. `bot` means "no
information yet". -/
inductive PT where
  | bot : PT
  | leaf : PT
  | stem : PT → PT
  | fork : PT → PT → PT

namespace PT

/-- The information order. -/
inductive Le : PT → PT → Prop where
  | bot (d) : Le bot d
  | leaf : Le leaf leaf
  | stem {a b} : Le a b → Le (stem a) (stem b)
  | fork {a b c d} : Le a b → Le c d → Le (fork a c) (fork b d)

theorem Le.refl : ∀ d, Le d d
  | .bot => .bot _
  | .leaf => .leaf
  | .stem a => .stem (Le.refl a)
  | .fork a b => .fork (Le.refl a) (Le.refl b)

theorem Le.trans {a b c : PT} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  induction h1 generalizing c with
  | bot d => exact .bot _
  | leaf => exact h2
  | stem _ ih => cases h2 with | stem h => exact .stem (ih h)
  | fork _ _ ih1 ih2 => cases h2 with | fork h h' => exact .fork (ih1 h) (ih2 h')

/-- The `n`-th approximant of application on lazy trees: the five rules, with
recursion depth bounded by `n`. -/
def papp : Nat → PT → PT → PT
  | 0, _, _ => bot
  | _ + 1, bot, _ => bot
  | _ + 1, leaf, z => stem z
  | _ + 1, stem u, z => fork u z
  | _ + 1, fork bot _, _ => bot
  | _ + 1, fork leaf y, _ => y
  | n + 1, fork (stem x) y, z => papp n (papp n x z) (papp n y z)
  | _ + 1, fork (fork _ _) _, bot => bot
  | _ + 1, fork (fork w _) _, leaf => w
  | n + 1, fork (fork _ x) _, stem u => papp n x u
  | n + 1, fork (fork _ _) y, fork u v => papp n (papp n y u) v

/-- Approximate application is monotone in the fuel and in both arguments. -/
theorem papp_mono : ∀ (n m : Nat) {d d' e e' : PT}, n ≤ m → Le d d' → Le e e' →
    Le (papp n d e) (papp m d' e') := by
  intro n
  induction n with
  | zero => intro m d d' e e' _ _ _; simp only [papp]; exact .bot _
  | succ n ih =>
    intro m d d' e e' hnm hd he
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hnm' : n ≤ m := by omega
    cases hd with
    | bot _ => simp only [papp]; exact .bot _
    | leaf => simp only [papp]; exact .stem he
    | stem h => simp only [papp]; exact .fork h he
    | fork hp hy =>
      cases hp with
      | bot _ => simp only [papp]; exact .bot _
      | leaf => simp only [papp]; exact hy
      | stem hx =>
        simp only [papp]
        exact ih m hnm' (ih m hnm' hx he) (ih m hnm' hy he)
      | fork hw hx =>
        cases he with
        | bot _ => simp only [papp]; exact .bot _
        | leaf => simp only [papp]; exact hw
        | stem hu => simp only [papp]; exact ih m hnm' hx hu
        | fork hu hv => simp only [papp]; exact ih m hnm' (ih m hnm' hy hu) hv

end PT

namespace Tm
open PT
variable {α : Type u}

/-- The `n`-th approximant of the denotation of a term. Variables carry no
information. -/
def sem (n : Nat) : Tm α → PT
  | L => .leaf
  | V _ => .bot
  | f ∙ a => papp n (sem n f) (sem n a)

theorem sem_mono {n m : Nat} (h : n ≤ m) : ∀ t : Tm α, Le (sem n t) (sem m t)
  | L => .leaf
  | V _ => .bot _
  | f ∙ a => papp_mono n m h (sem_mono h f) (sem_mono h a)

/-- `Approx d t`: the partial tree `d` is a finite prefix of the lazy normal
form of `t`. Each constructor of `d` is justified by a reduction of `t`. -/
inductive Approx : PT → Tm α → Prop where
  | bot (t) : Approx .bot t
  | leaf {t} : Red t L → Approx .leaf t
  | stem {d t u} : Red t (L ∙ u) → Approx d u → Approx (.stem d) t
  | fork {d e t u v} : Red t (L ∙ u ∙ v) → Approx d u → Approx e v →
      Approx (.fork d e) t

theorem Approx.expand {d : PT} {t t' : Tm α} (h : Red t t') (hd : Approx d t') :
    Approx d t := by
  cases hd with
  | bot => exact .bot _
  | leaf ht => exact .leaf (h.trans ht)
  | stem ht hu => exact .stem (h.trans ht) hu
  | fork ht hu hv => exact .fork (h.trans ht) hu hv

theorem Approx.reduce {d : PT} : ∀ {t t' : Tm α}, Red t t' → Approx d t → Approx d t' := by
  induction d with
  | bot => intro t t' _ _; exact .bot _
  | leaf =>
    intro t t' h hd
    cases hd with
    | leaf ht =>
      obtain ⟨c, h1, h2⟩ := red_confluent ht h
      have e := Normal.red (fun _ hp => par_L hp) h1
      subst e
      exact .leaf h2
  | stem d ih =>
    intro t t' h hd
    cases hd with
    | stem ht hu =>
      obtain ⟨c, h1, h2⟩ := red_confluent ht h
      obtain ⟨u', rfl, hu'⟩ := red_L1 h1
      exact .stem h2 (ih hu' hu)
  | fork d e ihd ihe =>
    intro t t' h hd
    cases hd with
    | fork ht hu hv =>
      obtain ⟨c, h1, h2⟩ := red_confluent ht h
      obtain ⟨u', v', rfl, hu', hv'⟩ := red_L2 h1
      exact .fork h2 (ihd hu' hu) (ihe hv' hv)

theorem Approx.mono {d d' : PT} (hle : Le d d') : ∀ {t : Tm α}, Approx d' t → Approx d t := by
  induction hle with
  | bot _ => intro t _; exact .bot _
  | leaf => intro t h; exact h
  | stem _ ih => intro t h; cases h with | stem ht hu => exact .stem ht (ih hu)
  | fork _ _ ih1 ih2 =>
    intro t h; cases h with | fork ht hu hv => exact .fork ht (ih1 hu) (ih2 hv)

/-- The fundamental lemma: approximate application respects approximation. -/
theorem papp_approx : ∀ (n : Nat) {d e : PT} {t s : Tm α},
    Approx d t → Approx e s → Approx (papp n d e) (t ∙ s) := by
  intro n
  induction n with
  | zero => intro d e t s _ _; simp only [papp]; exact .bot _
  | succ n ih =>
    intro d e t s hd he
    cases hd with
    | bot => simp only [papp]; exact .bot _
    | leaf ht => simp only [papp]; exact .stem (Red.app ht (.refl s)) he
    | stem ht hu => simp only [papp]; exact .fork (Red.app ht (.refl s)) hu he
    | fork ht hp hy =>
      cases hp with
      | bot => simp only [papp]; exact .bot _
      | leaf ha =>
        simp only [papp]
        refine Approx.expand ?_ hy
        exact (Red.app ht (.refl s)).trans
          ((Red.app (Red.app (Red.app (.refl L) ha) (.refl _)) (.refl s)).trans
            (.single (.k _ (Par.refl _))))
      | stem ha hx =>
        simp only [papp]
        refine Approx.expand ?_ (ih (ih hx he) (ih hy he))
        exact (Red.app ht (.refl s)).trans
          ((Red.app (Red.app (Red.app (.refl L) ha) (.refl _)) (.refl s)).trans
            (.single (.s (Par.refl _) (Par.refl _) (Par.refl _))))
      | fork ha hw hx =>
        cases he with
        | bot => simp only [papp]; exact .bot _
        | leaf hs =>
          simp only [papp]
          refine Approx.expand ?_ hw
          exact (Red.app ht hs).trans
            ((Red.app (Red.app (Red.app (.refl L) ha) (.refl _)) (.refl L)).trans
              (.single (.tl _ _ (Par.refl _))))
        | stem hs hu =>
          simp only [papp]
          refine Approx.expand ?_ (ih hx hu)
          exact (Red.app ht hs).trans
            ((Red.app (Red.app (Red.app (.refl L) ha) (.refl _)) (.refl _)).trans
              (.single (.ts _ _ (Par.refl _) (Par.refl _))))
        | fork hs hu hv =>
          simp only [papp]
          refine Approx.expand ?_ (ih (ih hy hu) hv)
          exact (Red.app ht hs).trans
            ((Red.app (Red.app (Red.app (.refl L) ha) (.refl _)) (.refl _)).trans
              (.single (.tf _ _ (Par.refl _) (Par.refl _) (Par.refl _))))

/-- **Adequacy, first half.** Every approximant of the denotation of `t` is a
prefix of the lazy normal form of `t`: the model never claims a constructor
that reduction does not produce. -/
theorem sem_approx (n : Nat) : ∀ t : Tm α, Approx (sem n t) t
  | L => .leaf (.refl _)
  | V _ => .bot _
  | f ∙ a => papp_approx n (sem_approx n f) (sem_approx n a)

/-- One parallel step costs at most one unit of fuel. -/
theorem sem_par {t t' : Tm α} (h : Par t t') : ∀ n, Le (sem n t') (sem (n + 1) t) := by
  induction h with
  | leaf => intro n; exact .leaf
  | var x => intro n; exact .bot _
  | app _ _ ihf iha =>
    intro n
    exact papp_mono n (n + 1) (Nat.le_succ n) (ihf n) (iha n)
  | @k y y' z _ ih =>
    intro n
    have e : sem (n + 1) (L ∙ L ∙ y ∙ z) = sem (n + 1) y := by simp only [sem, papp]
    rw [e]; exact ih n
  | @s x x' y y' z z' _ _ _ ihx ihy ihz =>
    intro n
    have e : sem (n + 1) (L ∙ (L ∙ x) ∙ y ∙ z)
        = papp n (papp n (sem (n + 1) x) (sem (n + 1) z))
            (papp n (sem (n + 1) y) (sem (n + 1) z)) := by simp only [sem, papp]
    rw [e]
    exact papp_mono n n (Nat.le_refl n)
      (papp_mono n n (Nat.le_refl n) (ihx n) (ihz n))
      (papp_mono n n (Nat.le_refl n) (ihy n) (ihz n))
  | @tl w w' x y _ ih =>
    intro n
    have e : sem (n + 1) (L ∙ (L ∙ w ∙ x) ∙ y ∙ L) = sem (n + 1) w := by
      simp only [sem, papp]
    rw [e]; exact ih n
  | @ts x x' u u' w y _ _ ihx ihu =>
    intro n
    have e : sem (n + 1) (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u))
        = papp n (sem (n + 1) x) (sem (n + 1) u) := by simp only [sem, papp]
    rw [e]
    exact papp_mono n n (Nat.le_refl n) (ihx n) (ihu n)
  | @tf y y' u u' v v' w x _ _ _ ihy ihu ihv =>
    intro n
    have e : sem (n + 1) (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u ∙ v))
        = papp n (papp n (sem (n + 1) y) (sem (n + 1) u)) (sem (n + 1) v) := by
      simp only [sem, papp]
    rw [e]
    exact papp_mono n n (Nat.le_refl n)
      (papp_mono n n (Nat.le_refl n) (ihy n) (ihu n)) (ihv n)

theorem sem_red {t t' : Tm α} (h : Red t t') : ∀ n, ∃ m, Le (sem n t') (sem m t) := by
  induction h with
  | refl => intro n; exact ⟨n, Le.refl _⟩
  | tail _ hp ih =>
    intro n
    obtain ⟨m, hm⟩ := ih (n + 1)
    exact ⟨m, (sem_par hp n).trans hm⟩

/-- **Adequacy, second half.** Every finite prefix of the lazy normal form of
`t` is reached by some approximant of its denotation. -/
theorem sem_complete {d : PT} {t : Tm α} (h : Approx d t) : ∃ n, Le d (sem n t) := by
  induction h with
  | bot t => exact ⟨0, .bot _⟩
  | leaf ht =>
    obtain ⟨m, hm⟩ := sem_red ht 0
    exact ⟨m, hm⟩
  | @stem d t u ht _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := sem_red ht (n + 1)
    have e : sem (n + 1) (L ∙ u) = .stem (sem (n + 1) u) := by simp only [sem, papp]
    rw [e] at hm
    exact ⟨m, (Le.stem (hn.trans (sem_mono (Nat.le_succ n) u))).trans hm⟩
  | @fork d e t u v ht _ _ ihu ihv =>
    obtain ⟨n1, h1⟩ := ihu
    obtain ⟨n2, h2⟩ := ihv
    obtain ⟨m, hm⟩ := sem_red ht (n1 + n2 + 1)
    have e : sem (n1 + n2 + 1) (L ∙ u ∙ v)
        = .fork (sem (n1 + n2 + 1) u) (sem (n1 + n2 + 1) v) := by simp only [sem, papp]
    rw [e] at hm
    exact ⟨m, (Le.fork (h1.trans (sem_mono (by omega) u))
      (h2.trans (sem_mono (by omega) v))).trans hm⟩

/-- A term has a head normal form when it reduces to a leaf, a stem or a fork. -/
def HNF (t : Tm α) : Prop :=
  Red t L ∨ (∃ u, Red t (L ∙ u)) ∨ (∃ u v, Red t (L ∙ u ∙ v))

/-- **Adequacy at the root.** The denotation of `t` is defined exactly when
`t` has a head normal form. -/
theorem sem_ne_bot_iff (t : Tm α) : (∃ n, sem n t ≠ .bot) ↔ HNF t := by
  constructor
  · rintro ⟨n, hn⟩
    have h := sem_approx n t
    generalize sem n t = d at h hn
    cases h with
    | bot => exact absurd rfl hn
    | leaf ht => exact .inl ht
    | stem ht _ => exact .inr (.inl ⟨_, ht⟩)
    | fork ht _ _ => exact .inr (.inr ⟨_, _, ht⟩)
  · rintro (h | ⟨u, h⟩ | ⟨u, v, h⟩)
    · obtain ⟨n, hn⟩ := sem_complete (Approx.leaf h)
      refine ⟨n, fun e => ?_⟩
      rw [e] at hn; cases hn
    · obtain ⟨n, hn⟩ := sem_complete (Approx.stem h (.bot u))
      refine ⟨n, fun e => ?_⟩
      rw [e] at hn; cases hn
    · obtain ⟨n, hn⟩ := sem_complete (Approx.fork h (.bot u) (.bot v))
      refine ⟨n, fun e => ?_⟩
      rw [e] at hn; cases hn

/-! ### The canonical theory -/

/-- Two terms are equal in the lazy-tree model when they have the same finite
prefixes, that is, the same lazy normal form. -/
def BTeq (t s : Tm α) : Prop := ∀ d, Approx d t ↔ Approx d s

theorem approx_app_congr {t t' s s' : Tm α}
    (h1 : ∀ d, Approx d t → Approx d t') (h2 : ∀ d, Approx d s → Approx d s') :
    ∀ d, Approx d (t ∙ s) → Approx d (t' ∙ s') := by
  intro d h
  obtain ⟨n, hn⟩ := sem_complete h
  exact Approx.mono hn (papp_approx n (h1 _ (sem_approx n t)) (h2 _ (sem_approx n s)))

theorem Conv.bteq {t s : Tm α} (h : Conv t s) : BTeq t s := by
  obtain ⟨c, h1, h2⟩ := church_rosser h
  intro d
  exact ⟨fun hd => Approx.expand h2 (Approx.reduce h1 hd),
         fun hd => Approx.expand h1 (Approx.reduce h2 hd)⟩

/-- The theory of the lazy-tree model. -/
def btTheory (α : Type u) : Theory α where
  rel := BTeq
  refl := fun _ _ => Iff.rfl
  symm := fun h d => (h d).symm
  trans := fun h1 h2 d => (h1 d).trans (h2 d)
  app := fun h1 h2 d =>
    ⟨approx_app_congr (fun d => (h1 d).mp) (fun d => (h2 d).mp) d,
     approx_app_congr (fun d => (h1 d).mpr) (fun d => (h2 d).mpr) d⟩
  conv := Conv.bteq

/-- A term with no head normal form has only the trivial approximation. -/
theorem approx_of_not_hnf {t : Tm α} (h : ¬ HNF t) {d : PT} (hd : Approx d t) :
    d = .bot := by
  cases hd with
  | bot => rfl
  | leaf ht => exact absurd (.inl ht) h
  | stem ht _ => exact absurd (.inr (.inl ⟨_, ht⟩)) h
  | fork ht _ _ => exact absurd (.inr (.inr ⟨_, _, ht⟩)) h

/-- **The theory is sensible.** All terms without a head normal form are
identified. -/
theorem bteq_of_not_hnf {t s : Tm α} (ht : ¬ HNF t) (hs : ¬ HNF s) : BTeq t s := by
  intro d
  constructor
  · intro h; rw [approx_of_not_hnf ht h]; exact .bot _
  · intro h; rw [approx_of_not_hnf hs h]; exact .bot _

/-- **The theory is consistent.** -/
theorem bt_consistent : ¬ BTeq (L : Tm α) (L ∙ L) := by
  intro h
  have h1 : Approx .leaf (L ∙ L : Tm α) := (h _).mp (.leaf (.refl _))
  cases h1 with
  | leaf ht =>
    obtain ⟨a', e, _⟩ := red_L1 ht
    cases e

/-! ### The canonical divergent term -/

/-- `K` as a term. -/
def kT : Tm α := L ∙ L
/-- `I` as a term. -/
def iT : Tm α := L ∙ (L ∙ (L ∙ L)) ∙ L
/-- `S x y` as a term. -/
def sT (x y : Tm α) : Tm α := L ∙ (L ∙ x) ∙ y
/-- The constructor-changing map, as a term. -/
def swapT : Tm α := L ∙ (L ∙ (L ∙ L) ∙ (kT ∙ L)) ∙ (kT ∙ (kT ∙ L))
/-- The canonical divergent term: the fixed point of `swapT`. -/
def omega : Tm α := sT (kT ∙ swapT) (sT iT iT) ∙ sT (kT ∙ swapT) (sT iT iT)

open TreeAlgebra in
theorem cls_omega (T : Theory α) : T.cls omega = fix swap := rfl

open TreeAlgebra in
/-- `omega` has no head normal form. -/
theorem omega_not_hnf : ¬ HNF (omega : Tm α) := by
  intro h
  have hf : Factorable (fix swap : TermModel α) := by
    rw [← cls_omega (convTheory α)]
    rcases h with h | ⟨u, h⟩ | ⟨u, v, h⟩
    · exact .inl ((convTheory α).cls_eq.mpr h.conv)
    · exact .inr (.inl ⟨(convTheory α).cls u, (convTheory α).cls_eq.mpr h.conv⟩)
    · exact .inr (.inr ⟨(convTheory α).cls u, (convTheory α).cls v,
        (convTheory α).cls_eq.mpr h.conv⟩)
  exact fixedPoint_swap_not_factorable termModel_nontrivial (fix_eq swap) hf

open TreeAlgebra in
/-- The separation lemma behind maximality. If a theory extends the lazy-tree
theory and relates two terms that some finite prefix tells apart, then its
model is trivial. -/
theorem separate (T : Theory α) (hBT : ∀ t s, BTeq t s → T.rel t s) :
    ∀ (d : PT) (t s : Tm α), T.rel t s → Approx d t → ¬ Approx d s →
      ¬ IsNontrivial T.Model := by
  intro d
  induction d with
  | bot => intro t s _ _ hns _; exact hns (.bot _)
  | leaf =>
    intro t s hrel hd hns hA
    cases hd with
    | leaf ht =>
      have et : T.cls t = △ := T.cls_eq.mpr (T.conv ht.conv)
      have ets : T.cls t = T.cls s := T.cls_eq.mpr hrel
      cases Classical.em (HNF s) with
      | inl hs =>
        rcases hs with hs | ⟨u, hs⟩ | ⟨u, v, hs⟩
        · exact hns (.leaf hs)
        · have es : T.cls s = △ ⬝ T.cls u := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_stem hA _ (et.symm.trans (ets.trans es))
        · have es : T.cls s = △ ⬝ T.cls u ⬝ T.cls v := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_fork hA _ _ (et.symm.trans (ets.trans es))
      | inr hs =>
        have eo : T.cls s = T.cls omega := T.cls_eq.mpr (hBT _ _ (bteq_of_not_hnf hs omega_not_hnf))
        have hf : Factorable (fix swap : T.Model) := by
          rw [← cls_omega T]
          exact .inl (eo.symm.trans (ets.symm.trans et))
        exact fixedPoint_swap_not_factorable hA (fix_eq swap) hf
  | stem d ih =>
    intro t s hrel hd hns hA
    cases hd with
    | @stem _ _ u ht hu =>
      have et : T.cls t = △ ⬝ T.cls u := T.cls_eq.mpr (T.conv ht.conv)
      have ets : T.cls t = T.cls s := T.cls_eq.mpr hrel
      cases Classical.em (HNF s) with
      | inl hs =>
        rcases hs with hs | ⟨u2, hs⟩ | ⟨u2, v2, hs⟩
        · have es : T.cls s = △ := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_stem hA _ (es.symm.trans (ets.symm.trans et))
        · have es : T.cls s = △ ⬝ T.cls u2 := T.cls_eq.mpr (T.conv hs.conv)
          have e : T.cls u = T.cls u2 := stem_inj (et.symm.trans (ets.trans es))
          exact ih u u2 (T.cls_eq.mp e) hu (fun h => hns (.stem hs h)) hA
        · have es : T.cls s = △ ⬝ T.cls u2 ⬝ T.cls v2 := T.cls_eq.mpr (T.conv hs.conv)
          exact stem_ne_fork hA _ _ _ (et.symm.trans (ets.trans es))
      | inr hs =>
        have eo : T.cls s = T.cls omega := T.cls_eq.mpr (hBT _ _ (bteq_of_not_hnf hs omega_not_hnf))
        have hf : Factorable (fix swap : T.Model) := by
          rw [← cls_omega T]
          exact .inr (.inl ⟨_, eo.symm.trans (ets.symm.trans et)⟩)
        exact fixedPoint_swap_not_factorable hA (fix_eq swap) hf
  | fork d e ihd ihe =>
    intro t s hrel hd hns hA
    cases hd with
    | @fork _ _ _ u v ht hu hv =>
      have et : T.cls t = △ ⬝ T.cls u ⬝ T.cls v := T.cls_eq.mpr (T.conv ht.conv)
      have ets : T.cls t = T.cls s := T.cls_eq.mpr hrel
      cases Classical.em (HNF s) with
      | inl hs =>
        rcases hs with hs | ⟨u2, hs⟩ | ⟨u2, v2, hs⟩
        · have es : T.cls s = △ := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_fork hA _ _ (es.symm.trans (ets.symm.trans et))
        · have es : T.cls s = △ ⬝ T.cls u2 := T.cls_eq.mpr (T.conv hs.conv)
          exact stem_ne_fork hA _ _ _ (es.symm.trans (ets.symm.trans et))
        · have es : T.cls s = △ ⬝ T.cls u2 ⬝ T.cls v2 := T.cls_eq.mpr (T.conv hs.conv)
          obtain ⟨e1, e2⟩ := fork_inj (et.symm.trans (ets.trans es))
          cases Classical.em (Approx d u2) with
          | inl h1 =>
            exact ihe v v2 (T.cls_eq.mp e2) hv (fun h => hns (.fork hs h1 h)) hA
          | inr h1 => exact ihd u u2 (T.cls_eq.mp e1) hu h1 hA
      | inr hs =>
        have eo : T.cls s = T.cls omega := T.cls_eq.mpr (hBT _ _ (bteq_of_not_hnf hs omega_not_hnf))
        have hf : Factorable (fix swap : T.Model) := by
          rw [← cls_omega T]
          exact .inr (.inr ⟨_, _, eo.symm.trans (ets.symm.trans et)⟩)
        exact fixedPoint_swap_not_factorable hA (fix_eq swap) hf

open TreeAlgebra in
/-- **Maximality.** Any theory that extends the lazy-tree theory and relates
two terms with different lazy normal forms relates all terms. With
`α = Empty` this is Hilbert–Post completeness on closed terms. -/
theorem bt_maximal (T : Theory α) (hBT : ∀ t s, BTeq t s → T.rel t s)
    {t s : Tm α} (hrel : T.rel t s) (hne : ¬ BTeq t s) : ∀ a b : Tm α, T.rel a b := by
  have htriv : ¬ IsNontrivial T.Model := by
    obtain ⟨d, hd⟩ := Classical.not_forall.mp hne
    cases Classical.em (Approx d t) with
    | inl h1 =>
      have h2 : ¬ Approx d s := fun h2 => hd ⟨fun _ => h2, fun _ => h1⟩
      exact separate T hBT d t s hrel h1 h2
    | inr h1 =>
      have h2 : Approx d s := Classical.byContradiction fun h2 =>
        hd ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      exact separate T hBT d s t (T.symm hrel) h2 h1
  intro a b
  apply Classical.byContradiction
  intro hab
  exact htriv ⟨T.cls a, T.cls b, fun h => hab (T.cls_eq.mp h)⟩

end Tm


/-! ## Further checks: intensional observation, uniformity, counting -/

namespace Tree
open Tm

/-- The identity as a tree. -/
def idT : Tree := fork (stem (stem leaf)) leaf
/-- A second, different tree that also computes the identity. -/
def idT' : Tree := fork (stem (stem leaf)) (stem leaf)

theorem idT_eval (z : Tree) : Eval idT z z :=
  Eval.s (Eval.stem _ _) (Eval.leaf _) (Eval.k _ _)

theorem idT'_eval (z : Tree) : Eval idT' z z :=
  Eval.s (Eval.stem _ _) (Eval.stem _ _) (Eval.k _ _)

/-- A program that reads the right child of a fork and reports whether it is
a leaf. -/
def probe : Tree :=
  fork (fork leaf leaf) (fork leaf (fork (fork tt (fork leaf ff)) leaf))

/-- **Intensional observation.** Two trees with identical behaviour are told
apart by a third, so replacing a program by a behaviourally equal one is
visible to reflective contexts. (That no *tree* chooses a canonical code for
each behaviour is `Tree.no_canonical_code`.) -/
theorem intensional_observation :
    (∀ z, Eval idT z z) ∧ (∀ z, Eval idT' z z)
    ∧ Eval probe idT tt ∧ Eval probe idT' ff :=
  ⟨idT_eval, idT'_eval,
   Eval.tfork (Eval.k _ _) (Eval.tleaf _ _ _),
   Eval.tfork (Eval.k _ _) (Eval.tstem (Eval.k _ _))⟩

/-- Substituting into a tree does nothing: trees have no variables. -/
theorem subst_toTm {α : Type u} {β : Type v} (σ : α → Tm β) :
    ∀ t : Tree, Tm.subst σ (toTm t) = toTm t
  | leaf => rfl
  | stem t => by show L ∙ Tm.subst σ (toTm t) = _; rw [subst_toTm σ t]; rfl
  | fork t s => by
    show L ∙ Tm.subst σ (toTm t) ∙ Tm.subst σ (toTm s) = _
    rw [subst_toTm σ t, subst_toTm σ s]; rfl

/-- **Uniformity.** If an open term reduces to a tree, then every instance of
it reduces to the same tree. A check that succeeds on a hypothesis succeeds
on everything the hypothesis stands for. -/
theorem uniform {α : Type u} {β : Type v} {t : Tm α} {c : Tree}
    (h : Red t (toTm c)) (σ : α → Tm β) : Red (Tm.subst σ t) (toTm c) := by
  have := h.subst σ
  rwa [subst_toTm] at this

/-! ### Counting programs -/

/-- `table n` lists, for sizes `n + 1` down to `1`, all trees with that many
nodes. -/
def table : Nat → List (List Tree)
  | 0 => [[leaf]]
  | n + 1 =>
    let tbl := table n
    let prev := tbl.tail
    let forks := (prev.zip prev.reverse).flatMap fun p =>
      p.1.flatMap fun t => p.2.map fun s => fork t s
    ((tbl.headD []).map stem ++ forks) :: tbl

/-- The number of trees with `n + 1` nodes, by enumeration. -/
def count (n : Nat) : Nat := ((table n).headD []).length

/-- Sanity check, not a general theorem: for up to eight nodes the number of
programs is the Motzkin sequence 1, 1, 2, 4, 9, 21, 51, 127. -/
example : (List.range 8).map count = [1, 1, 2, 4, 9, 21, 51, 127] := by rfl

set_option maxRecDepth 100000 in
/-- Every enumerated tree has the advertised size, for up to six nodes. -/
example : ∀ n ∈ List.range 6, ∀ t ∈ (table n).headD [], size t = n + 1 := by decide

end Tree


/-! ## The bare theory is strictly smaller than the canonical one -/

namespace Tm
variable {α : Type u}

theorem subst_omega {β : Type v} (σ : α → Tm β) : Tm.subst σ (omega : Tm α) = omega := rfl

/-- A variable and the divergent term are equal in the lazy-tree model but
not convertible: the five rules alone keep hypotheses apart from divergence. -/
theorem conv_ne_bteq (x : α) :
    BTeq (V x) (omega : Tm α) ∧ ¬ Conv (V x) (omega : Tm α) := by
  have hv : ¬ HNF (V x : Tm α) := by
    rintro (h | ⟨u, h⟩ | ⟨u, v, h⟩) <;> cases red_V h
  refine ⟨bteq_of_not_hnf hv omega_not_hnf, fun h => ?_⟩
  obtain ⟨c, h1, h2⟩ := church_rosser h
  cases red_V h1
  have h3 := h2.subst (fun _ => (L : Tm α))
  rw [subst_omega] at h3
  exact omega_not_hnf (.inl h3)

end Tm

/-! ## Code versus behaviour: predicates and partial equivalence relations -/

namespace Tree

/-- A type as a predicate on trees. -/
def Pred := Tree → Prop

/-- Function space on predicates: trees that send `P` into `Q`. Membership is
about code, and maps out of it may inspect that code. -/
def Pred.arrow (P Q : Pred) : Pred :=
  fun f => ∀ a, P a → ∃ b, Eval f a b ∧ Q b

/-- A type as a partial equivalence relation on trees: which trees inhabit it,
and which of them count as the same. -/
structure PER where
  rel : Tree → Tree → Prop
  symm : ∀ {a b}, rel a b → rel b a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c

/-- Function space on PERs: related inputs go to related outputs. Function
extensionality holds by construction. -/
def PER.arrow (R S : PER) : PER where
  rel := fun f g => ∀ a b, R.rel a b → ∃ c d, Eval f a c ∧ Eval g b d ∧ S.rel c d
  symm := by
    intro f g h a b hab
    obtain ⟨c, d, h1, h2, h3⟩ := h b a (R.symm hab)
    exact ⟨d, c, h2, h1, S.symm h3⟩
  trans := by
    intro f g h hfg hgh a b hab
    obtain ⟨c, d, h1, h2, h3⟩ := hfg a b hab
    obtain ⟨c', d', h1', h2', h3'⟩ := hgh b b (R.trans (R.symm hab) hab)
    have e := h2.det h1'
    subst e
    exact ⟨c, d', h1, h2', S.trans h3 h3'⟩

/-- Booleans as a PER. -/
def boolPER : PER where
  rel := fun a b => (a = tt ∧ b = tt) ∨ (a = ff ∧ b = ff)
  symm := by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨h2, h1⟩
    · exact .inr ⟨h2, h1⟩
  trans := by
    rintro a b c (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact .inl ⟨h1, h4⟩
    · rw [h2] at h3; cases h3
    · rw [h2] at h3; cases h3
    · exact .inr ⟨h1, h4⟩

/-- A total reflective test: is the argument a fork whose right child is a
leaf? -/
def probeTotal : Tree :=
  fork (fork ff (fork leaf ff))
    (fork leaf (fork (fork tt (fork leaf ff)) (fork leaf (fork leaf ff))))

/-- The test is total on all code: it is a legitimate map on the predicate of
all trees. -/
theorem probeTotal_total : ∀ t, ∃ b, Eval probeTotal t b ∧ (b = tt ∨ b = ff)
  | leaf => ⟨ff, Eval.tleaf _ _ _, .inr rfl⟩
  | stem _ => ⟨ff, Eval.tstem (Eval.k _ _), .inr rfl⟩
  | fork _ leaf => ⟨tt, Eval.tfork (Eval.k _ _) (Eval.tleaf _ _ _), .inl rfl⟩
  | fork _ (stem _) =>
    ⟨ff, Eval.tfork (Eval.k _ _) (Eval.tstem (Eval.k _ _)), .inr rfl⟩
  | fork _ (fork _ _) =>
    ⟨ff, Eval.tfork (Eval.k _ _) (Eval.tfork (Eval.k _ _) (Eval.k _ _)), .inr rfl⟩

/-- The two identities are the same function at every PER. -/
theorem idT_rel_idT' (R : PER) : (R.arrow R).rel idT idT' :=
  fun a b hab => ⟨a, b, idT_eval a, idT'_eval b, hab⟩

/-- **The gap between code and behaviour.** The reflective test is a map on
code but not on behaviours: it is not an element of `(R → R) → Bool` for any
PER `R`. -/
theorem probeTotal_not_extensional (R : PER) :
    ¬ ((R.arrow R).arrow boolPER).rel probeTotal probeTotal := by
  intro h
  obtain ⟨c, d, h1, h2, h3⟩ := h idT idT' (idT_rel_idT' R)
  have e1 : c = tt := h1.det (Eval.tfork (Eval.k _ _) (Eval.tleaf _ _ _))
  have e2 : d = ff := h2.det (Eval.tfork (Eval.k _ _) (Eval.tstem (Eval.k _ _)))
  subst e1 e2
  rcases h3 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

end Tree


/-! ## Soundness and completeness of the equational theory -/

namespace Tm
open TreeAlgebra
variable {α : Type u}

/-- Interpretation of a term in a tree algebra, given values for variables. -/
def interp {A : Type v} [TreeAlgebra A] (ρ : α → A) : Tm α → A
  | L => △
  | V x => ρ x
  | f ∙ a => interp ρ f ⬝ interp ρ a

/-- Convertible terms are equal in every tree algebra. -/
theorem Conv.interp_eq {A : Type v} [TreeAlgebra A] (ρ : α → A) {t s : Tm α}
    (h : Conv t s) : interp ρ t = interp ρ s := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app _ _ ih1 ih2 => show interp ρ _ ⬝ interp ρ _ = interp ρ _ ⬝ interp ρ _; rw [ih1, ih2]
  | k y z => exact ruleK _ _
  | s x y z => exact ruleS _ _ _
  | tl w x y => exact ruleLeaf _ _ _
  | ts w x y u => exact ruleStem _ _ _ _
  | tf w x y u v => exact ruleFork _ _ _ _ _

theorem interp_cls (t : Tm α) :
    interp (fun x => (convTheory α).cls (V x)) t = (convTheory α).cls t := by
  induction t with
  | L => rfl
  | V x => rfl
  | A f a ihf iha => show interp _ f ⬝ interp _ a = _; rw [ihf, iha]; rfl

/-- **Completeness.** Two terms are convertible exactly when they are equal in
every tree algebra under every assignment. -/
theorem conv_iff_valid {t s : Tm α} :
    Conv t s ↔ ∀ (A : Type u) [TreeAlgebra A] (ρ : α → A), interp ρ t = interp ρ s := by
  constructor
  · intro h A _ ρ; exact h.interp_eq ρ
  · intro h
    have := h (TermModel α) (fun x => (convTheory α).cls (V x))
    rw [interp_cls, interp_cls] at this
    exact (convTheory α).cls_eq.mp this

end Tm

/-! ## The lazy-tree model as a completed object

Lazy trees are ideals of partial trees. They form a total tree algebra in
which every element is `⊥`, a leaf, a stem or a fork. -/

namespace PT

theorem Le.bot_right {d : PT} (h : Le d .bot) : d = .bot := by cases h; rfl

/-- An ideal: a consistent, downward-closed set of finite approximations. -/
structure IsIdeal (S : PT → Prop) : Prop where
  bot : S .bot
  down : ∀ {d e}, Le d e → S e → S d
  dir : ∀ {d e}, S d → S e → ∃ f, S f ∧ Le d f ∧ Le e f

def botMem : PT → Prop
  | .bot => True
  | _ => False

def leafMem : PT → Prop
  | .bot => True
  | .leaf => True
  | _ => False

def stemMem (I : PT → Prop) : PT → Prop
  | .bot => True
  | .stem a => I a
  | _ => False

def forkMem (I J : PT → Prop) : PT → Prop
  | .bot => True
  | .fork a b => I a ∧ J b
  | _ => False

def appMem (I J : PT → Prop) (d : PT) : Prop :=
  ∃ n a b, I a ∧ J b ∧ Le d (papp n a b)

theorem botMem_ideal : IsIdeal botMem where
  bot := trivial
  down := by
    intro d e hle he
    cases hle with
    | bot _ => trivial
    | leaf => exact he
    | stem _ => exact False.elim he
    | fork _ _ => exact False.elim he
  dir := by
    intro d e hd he
    cases d with
    | bot => exact ⟨e, he, .bot _, Le.refl e⟩
    | leaf => exact False.elim hd
    | stem _ => exact False.elim hd
    | fork _ _ => exact False.elim hd

theorem leafMem_ideal : IsIdeal leafMem where
  bot := trivial
  down := by
    intro d e hle he
    cases hle with
    | bot _ => trivial
    | leaf => trivial
    | stem _ => exact False.elim he
    | fork _ _ => exact False.elim he
  dir := by
    intro d e hd he
    cases d with
    | bot => exact ⟨e, he, .bot _, Le.refl e⟩
    | leaf => exact ⟨.leaf, trivial, .leaf, by
        cases e with
        | bot => exact .bot _
        | leaf => exact .leaf
        | stem _ => exact False.elim he
        | fork _ _ => exact False.elim he⟩
    | stem _ => exact False.elim hd
    | fork _ _ => exact False.elim hd

theorem stemMem_ideal {I : PT → Prop} (hI : IsIdeal I) : IsIdeal (stemMem I) where
  bot := trivial
  down := by
    intro d e hle he
    cases hle with
    | bot _ => trivial
    | leaf => exact False.elim he
    | stem h => exact hI.down h he
    | fork _ _ => exact False.elim he
  dir := by
    intro d e hd he
    cases d with
    | bot => exact ⟨e, he, .bot _, Le.refl e⟩
    | leaf => exact False.elim hd
    | stem a =>
      cases e with
      | bot => exact ⟨.stem a, hd, Le.refl _, .bot _⟩
      | leaf => exact False.elim he
      | stem b =>
        obtain ⟨f, hf, h1, h2⟩ := hI.dir hd he
        exact ⟨.stem f, hf, .stem h1, .stem h2⟩
      | fork _ _ => exact False.elim he
    | fork _ _ => exact False.elim hd

theorem forkMem_ideal {I J : PT → Prop} (hI : IsIdeal I) (hJ : IsIdeal J) :
    IsIdeal (forkMem I J) where
  bot := trivial
  down := by
    intro d e hle he
    cases hle with
    | bot _ => trivial
    | leaf => exact False.elim he
    | stem _ => exact False.elim he
    | fork h1 h2 => exact ⟨hI.down h1 he.1, hJ.down h2 he.2⟩
  dir := by
    intro d e hd he
    cases d with
    | bot => exact ⟨e, he, .bot _, Le.refl e⟩
    | leaf => exact False.elim hd
    | stem _ => exact False.elim hd
    | fork a b =>
      cases e with
      | bot => exact ⟨.fork a b, hd, Le.refl _, .bot _⟩
      | leaf => exact False.elim he
      | stem _ => exact False.elim he
      | fork a' b' =>
        obtain ⟨f, hf, h1, h2⟩ := hI.dir hd.1 he.1
        obtain ⟨g, hg, h3, h4⟩ := hJ.dir hd.2 he.2
        exact ⟨.fork f g, ⟨hf, hg⟩, .fork h1 h3, .fork h2 h4⟩

theorem appMem_ideal {I J : PT → Prop} (hI : IsIdeal I) (hJ : IsIdeal J) :
    IsIdeal (appMem I J) where
  bot := ⟨0, .bot, .bot, hI.bot, hJ.bot, .bot _⟩
  down := by
    rintro d e hle ⟨n, a, b, ha, hb, h⟩
    exact ⟨n, a, b, ha, hb, hle.trans h⟩
  dir := by
    rintro d e ⟨n, a, b, ha, hb, h⟩ ⟨m, a', b', ha', hb', h'⟩
    obtain ⟨a'', ha'', h1, h2⟩ := hI.dir ha ha'
    obtain ⟨b'', hb'', h3, h4⟩ := hJ.dir hb hb'
    refine ⟨papp (n + m) a'' b'', ⟨n + m, a'', b'', ha'', hb'', Le.refl _⟩, ?_, ?_⟩
    · exact h.trans (papp_mono n (n + m) (by omega) h1 h3)
    · exact h'.trans (papp_mono m (n + m) (by omega) h2 h4)

end PT

/-- A lazy tree: an ideal of partial trees. -/
structure Lazy where
  mem : PT → Prop
  ideal : PT.IsIdeal mem

namespace Lazy
open PT

theorem ext {I J : Lazy} (h : ∀ d, I.mem d ↔ J.mem d) : I = J := by
  cases I with | mk m1 i1 =>
  cases J with | mk m2 i2 =>
  have e : m1 = m2 := funext fun d => propext (h d)
  subst e
  rfl

/-- The undefined lazy tree. -/
def bot : Lazy := ⟨botMem, botMem_ideal⟩
def leaf : Lazy := ⟨leafMem, leafMem_ideal⟩
def stem (I : Lazy) : Lazy := ⟨stemMem I.mem, stemMem_ideal I.ideal⟩
def fork (I J : Lazy) : Lazy := ⟨forkMem I.mem J.mem, forkMem_ideal I.ideal J.ideal⟩
/-- Application: the union of all finite approximants. -/
def app (I J : Lazy) : Lazy := ⟨appMem I.mem J.mem, appMem_ideal I.ideal J.ideal⟩

theorem app_leaf (J : Lazy) : app leaf J = stem J := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; trivial
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; trivial
      | leaf =>
        simp only [papp] at hle
        cases hle with
        | bot _ => trivial
        | stem h => exact J.ideal.down h hb
      | stem _ => exact False.elim ha
      | fork _ _ => exact False.elim ha
  · intro h
    cases d with
    | bot => exact (app leaf J).ideal.bot
    | leaf => exact False.elim h
    | stem a => exact ⟨0 + 1, .leaf, a, trivial, h, by simp only [papp]; exact Le.refl _⟩
    | fork _ _ => exact False.elim h

theorem app_stem (I J : Lazy) : app (stem I) J = fork I J := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; trivial
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; trivial
      | leaf => exact False.elim ha
      | stem a' =>
        simp only [papp] at hle
        cases hle with
        | bot _ => trivial
        | fork h1 h2 => exact ⟨I.ideal.down h1 ha, J.ideal.down h2 hb⟩
      | fork _ _ => exact False.elim ha
  · intro h
    cases d with
    | bot => exact (app (stem I) J).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork a b =>
      exact ⟨0 + 1, .stem a, b, h.1, h.2, by simp only [papp]; exact Le.refl _⟩

theorem app_K (Y Z : Lazy) : app (fork leaf Y) Z = Y := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; exact Y.ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; exact Y.ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [papp] at hle; cases hle; exact Y.ideal.bot
        | leaf => simp only [papp] at hle; exact Y.ideal.down hle ha.2
        | stem _ => exact False.elim ha.1
        | fork _ _ => exact False.elim ha.1
  · intro h
    exact ⟨0 + 1, .fork .leaf d, .bot, ⟨trivial, h⟩, Z.ideal.bot,
      by simp only [papp]; exact Le.refl _⟩

theorem app_S (X Y Z : Lazy) :
    app (fork (stem X) Y) Z = app (app X Z) (app Y Z) := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
        | leaf => exact False.elim ha.1
        | stem x =>
          simp only [papp] at hle
          exact ⟨n, papp n x b, papp n y b, ⟨n, x, b, ha.1, hb, Le.refl _⟩,
            ⟨n, y, b, ha.2, hb, Le.refl _⟩, hle⟩
        | fork _ _ => exact False.elim ha.1
  · rintro ⟨n, a, b, ⟨n1, x, z1, hx, hz1, h1⟩, ⟨n2, y, z2, hy, hz2, h2⟩, hle⟩
    obtain ⟨z, hz, hz1', hz2'⟩ := Z.ideal.dir hz1 hz2
    refine ⟨(n + n1 + n2) + 1, .fork (.stem x) y, z, ⟨hx, hy⟩, hz, ?_⟩
    simp only [papp]
    exact hle.trans (papp_mono n (n + n1 + n2) (by omega)
      (h1.trans (papp_mono n1 (n + n1 + n2) (by omega) (Le.refl x) hz1'))
      (h2.trans (papp_mono n2 (n + n1 + n2) (by omega) (Le.refl y) hz2')))

theorem app_tl (W X Y : Lazy) : app (fork (fork W X) Y) leaf = W := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; exact W.ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; exact W.ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [papp] at hle; cases hle; exact W.ideal.bot
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork w x =>
          cases b with
          | bot => simp only [papp] at hle; cases hle; exact W.ideal.bot
          | leaf => simp only [papp] at hle; exact W.ideal.down hle ha.1.1
          | stem _ => exact False.elim hb
          | fork _ _ => exact False.elim hb
  · intro h
    exact ⟨0 + 1, .fork (.fork d .bot) .bot, .leaf, ⟨⟨h, X.ideal.bot⟩, Y.ideal.bot⟩,
      trivial, by simp only [papp]; exact Le.refl _⟩

theorem app_ts (W X Y U : Lazy) : app (fork (fork W X) Y) (stem U) = app X U := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork w x =>
          cases b with
          | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
          | leaf => exact False.elim hb
          | stem u => simp only [papp] at hle; exact ⟨n, x, u, ha.1.2, hb, hle⟩
          | fork _ _ => exact False.elim hb
  · rintro ⟨n, x, u, hx, hu, hle⟩
    exact ⟨n + 1, .fork (.fork .bot x) .bot, .stem u, ⟨⟨W.ideal.bot, hx⟩, Y.ideal.bot⟩,
      hu, by simp only [papp]; exact hle⟩

theorem app_tf (W X Y U V : Lazy) :
    app (fork (fork W X) Y) (fork U V) = app (app Y U) V := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork w x =>
          cases b with
          | bot => simp only [papp] at hle; cases hle; exact (app _ _).ideal.bot
          | leaf => exact False.elim hb
          | stem _ => exact False.elim hb
          | fork u v =>
            simp only [papp] at hle
            exact ⟨n, papp n y u, v, ⟨n, y, u, ha.2, hb.1, Le.refl _⟩, hb.2, hle⟩
  · rintro ⟨n, a, v, ⟨m, y, u, hy, hu, h1⟩, hv, hle⟩
    refine ⟨(n + m) + 1, .fork (.fork .bot .bot) y, .fork u v,
      ⟨⟨W.ideal.bot, X.ideal.bot⟩, hy⟩, ⟨hu, hv⟩, ?_⟩
    simp only [papp]
    exact hle.trans (papp_mono n (n + m) (by omega)
      (h1.trans (papp_mono m (n + m) (by omega) (Le.refl y) (Le.refl u))) (Le.refl v))

/-- **Lazy trees form a total tree algebra.** -/
instance : TreeAlgebra Lazy where
  node := leaf
  app := app
  ruleK := by intro y z; simp only [app_leaf, app_stem, app_K]
  ruleS := by intro x y z; simp only [app_leaf, app_stem, app_S]
  ruleLeaf := by intro w x y; simp only [app_leaf, app_stem, app_tl]
  ruleStem := by intro w x y u; simp only [app_leaf, app_stem, app_ts]
  ruleFork := by intro w x y u v; simp only [app_leaf, app_stem, app_tf]

open TreeAlgebra in
theorem nontrivial : IsNontrivial Lazy :=
  ⟨leaf, bot, fun h => by
    have : bot.mem .leaf := h ▸ (trivial : leaf.mem .leaf)
    exact this⟩

end Lazy


namespace Lazy
open PT TreeAlgebra

/-- **Lazy trees solve `D ≅ (1 + D + D × D)⊥`.** Every lazy tree is `⊥`, the
leaf, a stem or a fork. -/
theorem shape (I : Lazy) :
    I = bot ∨ I = leaf ∨ (∃ J, I = stem J) ∨ (∃ J K, I = fork J K) := by
  cases Classical.em (∀ d, I.mem d → d = .bot) with
  | inl h =>
    left
    apply ext
    intro d
    constructor
    · intro hd; rw [h d hd]; trivial
    · intro hd
      cases d with
      | bot => exact I.ideal.bot
      | leaf => exact False.elim hd
      | stem _ => exact False.elim hd
      | fork _ _ => exact False.elim hd
  | inr h =>
    obtain ⟨d, hd⟩ := Classical.not_forall.mp h
    have hmem : I.mem d := Classical.byContradiction fun hn => hd (fun hm => absurd hm hn)
    have hne : d ≠ .bot := fun e => hd (fun _ => e)
    right
    cases d with
    | bot => exact absurd rfl hne
    | leaf =>
      left
      apply ext
      intro e
      constructor
      · intro he
        obtain ⟨f, _, h1, h2⟩ := I.ideal.dir hmem he
        cases h1
        cases h2 <;> trivial
      · intro he
        cases e with
        | bot => exact I.ideal.bot
        | leaf => exact hmem
        | stem _ => exact False.elim he
        | fork _ _ => exact False.elim he
    | stem d0 =>
      right; left
      refine ⟨⟨fun a => I.mem (.stem a), ?_⟩, ?_⟩
      · refine ⟨I.ideal.down (.stem (.bot _)) hmem, ?_, ?_⟩
        · intro a b hle hb; exact I.ideal.down (.stem hle) hb
        · intro a b ha hb
          obtain ⟨f, hf, h1, h2⟩ := I.ideal.dir ha hb
          cases h1 with
          | stem h1' => cases h2 with | stem h2' => exact ⟨_, hf, h1', h2'⟩
      · apply ext
        intro e
        constructor
        · intro he
          obtain ⟨f, _, h1, h2⟩ := I.ideal.dir hmem he
          cases h1 with
          | stem _ =>
            cases h2 with
            | bot _ => trivial
            | stem _ => exact he
        · intro he
          cases e with
          | bot => exact I.ideal.bot
          | leaf => exact False.elim he
          | stem a => exact he
          | fork _ _ => exact False.elim he
    | fork d1 d2 =>
      right; right
      refine ⟨⟨fun a => I.mem (.fork a .bot), ?_⟩, ⟨fun b => I.mem (.fork .bot b), ?_⟩, ?_⟩
      · refine ⟨I.ideal.down (.fork (.bot _) (.bot _)) hmem, ?_, ?_⟩
        · intro a b hle hb; exact I.ideal.down (.fork hle (.bot _)) hb
        · intro a b ha hb
          obtain ⟨f, hf, h1, h2⟩ := I.ideal.dir ha hb
          cases h1 with
          | fork h1' _ =>
            cases h2 with
            | fork h2' _ =>
              exact ⟨_, I.ideal.down (.fork (Le.refl _) (.bot _)) hf, h1', h2'⟩
      · refine ⟨I.ideal.down (.fork (.bot _) (.bot _)) hmem, ?_, ?_⟩
        · intro a b hle hb; exact I.ideal.down (.fork (.bot _) hle) hb
        · intro a b ha hb
          obtain ⟨f, hf, h1, h2⟩ := I.ideal.dir ha hb
          cases h1 with
          | fork _ h1' =>
            cases h2 with
            | fork _ h2' =>
              exact ⟨_, I.ideal.down (.fork (.bot _) (Le.refl _)) hf, h1', h2'⟩
      · apply ext
        intro e
        constructor
        · intro he
          obtain ⟨f, _, h1, h2⟩ := I.ideal.dir hmem he
          cases h1 with
          | fork _ _ =>
            cases h2 with
            | bot _ => trivial
            | fork _ _ =>
              exact ⟨I.ideal.down (.fork (Le.refl _) (.bot _)) he,
                     I.ideal.down (.fork (.bot _) (Le.refl _)) he⟩
        · intro he
          cases e with
          | bot => exact I.ideal.bot
          | leaf => exact False.elim he
          | stem _ => exact False.elim he
          | fork a b =>
            obtain ⟨f, hf, h1, h2⟩ := I.ideal.dir he.1 he.2
            cases h1 with
            | fork h1a _ =>
              cases h2 with
              | fork _ h2b => exact I.ideal.down (.fork h1a h2b) hf

/-- In the lazy-tree model `⊥` is the element outside the three shapes. -/
theorem bot_not_factorable : ¬ Factorable (bot : Lazy) := by
  rintro (h | ⟨u, h⟩ | ⟨u, v, h⟩)
  · have hm : (leaf : Lazy).mem .leaf := trivial
    have h' : bot = leaf := h
    rw [← h'] at hm
    exact hm
  · have h' : bot = stem u := h.trans (app_leaf u)
    have hm : (stem u).mem (.stem .bot) := u.ideal.bot
    rw [← h'] at hm
    exact hm
  · have h' : bot = fork u v := h.trans ((congrArg (fun x => app x v) (app_leaf u)).trans (app_stem u v))
    have hm : (fork u v).mem (.fork .bot .bot) := ⟨u.ideal.bot, v.ideal.bot⟩
    rw [← h'] at hm
    exact hm

/-- Every lazy tree is `⊥` or factorable, and never both. -/
theorem bot_or_factorable (I : Lazy) : I = bot ∨ Factorable I := by
  rcases shape I with h | h | ⟨J, h⟩ | ⟨J, K, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨J, h.trans (app_leaf J).symm⟩))
  · refine .inr (.inr (.inr ⟨J, K, h.trans ?_⟩))
    exact ((congrArg (fun x => app x K) (app_leaf J)).trans (app_stem J K)).symm

end Lazy

namespace Tm
open PT TreeAlgebra
variable {α : Type u}

/-- The denotation of a term in the lazy-tree model. Variables denote `⊥`. -/
def den (t : Tm α) : Lazy := interp (fun _ => Lazy.bot) t

/-- The denotation is the union of the finite approximants. -/
theorem mem_den (t : Tm α) (d : PT) : (den t).mem d ↔ ∃ n, Le d (sem n t) := by
  induction t generalizing d with
  | L =>
    show leafMem d ↔ ∃ n, Le d .leaf
    constructor
    · intro h
      cases d with
      | bot => exact ⟨0, .bot _⟩
      | leaf => exact ⟨0, .leaf⟩
      | stem _ => exact False.elim h
      | fork _ _ => exact False.elim h
    · rintro ⟨_, h⟩; cases h <;> trivial
  | V x =>
    show botMem d ↔ ∃ n, Le d .bot
    constructor
    · intro h
      cases d with
      | bot => exact ⟨0, .bot _⟩
      | leaf => exact False.elim h
      | stem _ => exact False.elim h
      | fork _ _ => exact False.elim h
    · rintro ⟨_, h⟩; cases h; trivial
  | A f a ihf iha =>
    show appMem (den f).mem (den a).mem d ↔ ∃ n, Le d (papp n (sem n f) (sem n a))
    constructor
    · rintro ⟨n, a', b', ha', hb', hle⟩
      obtain ⟨n1, h1⟩ := (ihf a').mp ha'
      obtain ⟨n2, h2⟩ := (iha b').mp hb'
      exact ⟨n + n1 + n2, hle.trans (papp_mono n (n + n1 + n2) (by omega)
        (h1.trans (sem_mono (by omega) f)) (h2.trans (sem_mono (by omega) a)))⟩
    · rintro ⟨n, hle⟩
      exact ⟨n, sem n f, sem n a, (ihf _).mpr ⟨n, Le.refl _⟩, (iha _).mpr ⟨n, Le.refl _⟩, hle⟩

/-- **Adequacy in the completed model.** The denotation of a term is exactly
the set of finite prefixes of its lazy normal form. -/
theorem mem_den_iff_approx (t : Tm α) (d : PT) : (den t).mem d ↔ Approx d t := by
  rw [mem_den]
  constructor
  · rintro ⟨n, h⟩; exact Approx.mono h (sem_approx n t)
  · exact sem_complete

/-- **The theory of the lazy-tree model is the lazy-tree theory.** -/
theorem den_eq_iff (t s : Tm α) : den t = den s ↔ BTeq t s := by
  constructor
  · intro h d
    rw [← mem_den_iff_approx, ← mem_den_iff_approx, h]
  · intro h
    apply Lazy.ext
    intro d
    rw [mem_den_iff_approx, mem_den_iff_approx]
    exact h d

/-- A term denotes `⊥` exactly when it has no head normal form. -/
theorem den_eq_bot_iff (t : Tm α) : den t = Lazy.bot ↔ ¬ HNF t := by
  constructor
  · intro h hh
    have key : ∀ d, Approx d t → d = .bot := by
      intro d hd
      have hm : (den t).mem d := (mem_den_iff_approx t d).mpr hd
      rw [h] at hm
      cases d with
      | bot => rfl
      | leaf => exact False.elim hm
      | stem _ => exact False.elim hm
      | fork _ _ => exact False.elim hm
    rcases hh with h1 | ⟨u, h1⟩ | ⟨u, v, h1⟩
    · cases key _ (Approx.leaf h1)
    · cases key _ (Approx.stem h1 (.bot u))
    · cases key _ (Approx.fork h1 (.bot u) (.bot v))
  · intro h
    apply Lazy.ext
    intro d
    rw [mem_den_iff_approx]
    constructor
    · intro hd; rw [approx_of_not_hnf h hd]; trivial
    · intro hd
      cases d with
      | bot => exact .bot _
      | leaf => exact False.elim hd
      | stem _ => exact False.elim hd
      | fork _ _ => exact False.elim hd

end Tm

/-! ## From a reflexive object to a tree algebra

The converse direction, in its algebraic form. Any object with a retraction
onto its lifted sum of shapes, together with an application satisfying the
recursive program, is a tree algebra. Existence of such an application is
where recursion in the ambient category is used; `Lazy` is an instance. -/

/-- The lifted sum `(1 + U + U × U)⊥`. -/
inductive Shape (U : Type u) where
  | bot : Shape U
  | leaf : Shape U
  | stem : U → Shape U
  | fork : U → U → Shape U

/-- A tree-reflexive object: `Shape U` is a retract of `U`, and `app` is a
fixed point of the evaluator. -/
structure TreeReflexive (U : Type u) where
  c : Shape U → U
  d : U → Shape U
  dc : ∀ s, d (c s) = s
  app : U → U → U
  app_eq : ∀ a z, app a z =
    match d a with
    | .bot => c .bot
    | .leaf => c (.stem z)
    | .stem u => c (.fork u z)
    | .fork p y =>
      match d p with
      | .bot => c .bot
      | .leaf => y
      | .stem x => app (app x z) (app y z)
      | .fork w x =>
        match d z with
        | .bot => c .bot
        | .leaf => w
        | .stem u => app x u
        | .fork u v => app (app y u) v

namespace TreeReflexive
variable {U : Type u} (T : TreeReflexive U)

theorem app_leaf (z : U) : T.app (T.c .leaf) z = T.c (.stem z) := by
  rw [T.app_eq]; simp only [T.dc]

theorem app_stem (u z : U) : T.app (T.c (.stem u)) z = T.c (.fork u z) := by
  rw [T.app_eq]; simp only [T.dc]

/-- **Every tree-reflexive object is a tree algebra.** -/
@[instance_reducible] def toTreeAlgebra : TreeAlgebra U where
  node := T.c .leaf
  app := T.app
  ruleK := by
    intro y z
    rw [T.app_leaf, T.app_stem, T.app_eq]; simp only [T.dc]
  ruleS := by
    intro x y z
    rw [T.app_leaf, T.app_leaf, T.app_stem,
      T.app_eq (T.c (.fork (T.c (.stem x)) y)) z]
    simp only [T.dc]
  ruleLeaf := by
    intro w x y
    rw [T.app_leaf, T.app_stem, T.app_leaf, T.app_stem,
      T.app_eq (T.c (.fork (T.c (.fork w x)) y)) (T.c .leaf)]
    simp only [T.dc]
  ruleStem := by
    intro w x y u
    rw [T.app_leaf w, T.app_stem, T.app_leaf (T.c (.fork w x)), T.app_stem, T.app_leaf u,
      T.app_eq (T.c (.fork (T.c (.fork w x)) y)) (T.c (.stem u))]
    simp only [T.dc]
  ruleFork := by
    intro w x y u v
    rw [T.app_leaf w, T.app_stem, T.app_leaf (T.c (.fork w x)), T.app_stem, T.app_leaf u,
      T.app_stem u v,
      T.app_eq (T.c (.fork (T.c (.fork w x)) y)) (T.c (.fork u v))]
    simp only [T.dc]

end TreeReflexive


end TreeCalculus

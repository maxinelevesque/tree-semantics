/-
# A tree-reflexive object whose application is not the least fixed point

`TreeReflexive` asks that application be *a* fixed point of the evaluator, not
the least one. This module shows that the difference is visible in the
equational theory. On the lazy trees, with the same structure maps `c` and `d`
as `Lazy.treeReflexive`, I take application to be the least fixed point of the
evaluator with one extra clause: `S I I` applied to itself is a leaf. The
extra clause is consistent with the evaluator because the evaluator sends
`S I I (S I I)` to itself, and it keeps the approximants monotone because
`S I I` is a total finite tree, hence maximal, below which the old clauses
give at most a leaf.

The result is a bijective tree-reflexive object in which `S I I (S I I)`, a
term without head normal form, is a leaf, while `Ω` is `⊥`. Its closed theory
is consistent, has a term model with a bottom (`Tm.closed_bijective_iff`), and
is not sensible; it differs from the lazy-tree theory, which identifies the
two terms. So the theories of tree-reflexive objects are not all sensible, and
the lazy-tree theory is not the only one.

* `PT.pappE`, `PT.pappE_mono`, `PT.pappE_sii_le`   the modified approximants, monotone
* `Lazy.appE`, `Lazy.appE_S`, ...       the modified application satisfies the five rules
* **`Lazy.easyReflexive`**              a tree-reflexive object, with `c` a bijection
* `Lazy.appE_sii`, `Lazy.app_sii`       `S I I (S I I)` is a leaf there and `⊥` in the least one
* `Lazy.appE_ne_app`                    application is not determined by `c` and `d`
* `Tm.sii_not_hnf`                      `S I I (S I I)` has no head normal form
* **`Tm.easy_not_sensible`**            the theory of a bijective tree-reflexive object
                                        need not be sensible
* `Tm.sii_consistent`                   `S I I (S I I) = △` belongs to a consistent closed theory
                                        whose term model has a bottom

Not proved here: which other terms without head normal form can be given a
shape in this way (only `S I I (S I I)` is treated); whether the theory of
`Lazy.easyReflexive` is maximal among consistent theories, as the lazy-tree
theory is; and a description of all fixed points of the evaluator on the lazy
trees.
-/
import TreeCalculus.Theories

namespace TreeCalculus

deriving instance DecidableEq for PT

namespace PT

/-- `I = △ (△ (△ △)) △` as a partial tree. -/
def iPT : PT := fork (stem (stem leaf)) leaf
/-- `S I I` as a partial tree. -/
def siiPT : PT := fork (stem iPT) iPT

/-- Approximate application with one extra clause: `S I I` applied to itself
is a leaf. Every other clause is that of `papp`. -/
def pappE : Nat → PT → PT → PT
  | 0, _, _ => bot
  | _ + 1, bot, _ => bot
  | _ + 1, leaf, z => stem z
  | _ + 1, stem u, z => fork u z
  | _ + 1, fork bot _, _ => bot
  | _ + 1, fork leaf y, _ => y
  | n + 1, fork (stem x) y, z =>
    if fork (stem x) y = siiPT ∧ z = siiPT then leaf
    else pappE n (pappE n x z) (pappE n y z)
  | _ + 1, fork (fork _ _) _, bot => bot
  | _ + 1, fork (fork w _) _, leaf => w
  | n + 1, fork (fork _ x) _, stem u => pappE n x u
  | n + 1, fork (fork _ _) y, fork u v => pappE n (pappE n y u) v

example : pappE 1 siiPT siiPT = leaf := by decide
example : papp 5 siiPT siiPT = bot := by decide

theorem pappE_sii (n : Nat) : pappE (n + 1) siiPT siiPT = leaf := by
  show pappE (n + 1) (fork (stem iPT) iPT) siiPT = leaf
  simp only [pappE, siiPT, and_self, ↓reduceIte]

theorem pappE_iPT_sii : pappE 2 iPT siiPT = siiPT := by decide

/-- A partial tree without `⊥`. -/
def Total : PT → Prop
  | bot => False
  | leaf => True
  | stem a => Total a
  | fork a b => Total a ∧ Total b

/-- Total partial trees are maximal. -/
theorem eq_of_total_le {t d : PT} (ht : Total t) (h : Le t d) : d = t := by
  induction h with
  | bot _ => exact ht.elim
  | leaf => rfl
  | stem _ ih => rw [ih ht]
  | fork _ _ ih1 ih2 => rw [ih1 ht.1, ih2 ht.2]

theorem siiPT_total : Total siiPT := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- Below `I`, both approximations of application return a prefix of the argument. -/
theorem pappE_I : ∀ (k : Nat) {x : PT} (e : PT), Le x iPT → Le (pappE k x e) e := by
  intro k x e hx
  cases k with
  | zero => exact .bot _
  | succ k =>
    unfold iPT at hx
    cases hx with
    | bot => simp only [pappE]; exact .bot _
    | fork h1 h2 =>
      cases h1 with
      | bot => simp only [pappE]; exact .bot _
      | stem h1 =>
        simp only [pappE]
        split
        · rename_i hs
          obtain ⟨h, -⟩ := hs
          simp only [siiPT, iPT, fork.injEq, stem.injEq] at h
          obtain ⟨rfl, -⟩ := h
          cases h1
        cases k with
        | zero => simp only [pappE]; exact .bot _
        | succ j =>
          cases h1 with
          | bot => simp only [pappE]; exact .bot _
          | stem h1 =>
            cases h1 with
            | bot =>
              cases h2 with
              | bot => simp only [pappE]; exact .bot _
              | leaf => simp only [pappE]; exact .bot _
            | leaf =>
              cases h2 with
              | bot => simp only [pappE]; exact Le.refl _
              | leaf => simp only [pappE]; exact Le.refl _

theorem papp_I : ∀ (k : Nat) {x : PT} (e : PT), Le x iPT → Le (papp k x e) e := by
  intro k x e hx
  cases k with
  | zero => exact .bot _
  | succ k =>
    unfold iPT at hx
    cases hx with
    | bot => simp only [papp]; exact .bot _
    | fork h1 h2 =>
      cases h1 with
      | bot => simp only [papp]; exact .bot _
      | stem h1 =>
        simp only [papp]
        cases k with
        | zero => simp only [papp]; exact .bot _
        | succ j =>
          cases h1 with
          | bot => simp only [papp]; exact .bot _
          | stem h1 =>
            cases h1 with
            | bot =>
              cases h2 with
              | bot => simp only [papp]; exact .bot _
              | leaf => simp only [papp]; exact .bot _
            | leaf =>
              cases h2 with
              | bot => simp only [papp]; exact Le.refl _
              | leaf => simp only [papp]; exact Le.refl _

/-- Below `S I I` applied to itself, the new application yields at most a leaf. -/
theorem pappE_sii_le : ∀ (k : Nat) {d e : PT}, Le d siiPT → Le e siiPT →
    Le (pappE k d e) leaf := by
  intro k
  induction k with
  | zero => intro d e _ _; exact .bot _
  | succ k ih =>
    intro d e hd he
    have hd' : Le d (fork (stem iPT) iPT) := hd
    cases hd' with
    | bot => simp only [pappE]; exact .bot _
    | fork h1 h2 =>
      cases h1 with
      | bot => simp only [pappE]; exact .bot _
      | stem hx =>
        simp only [pappE]
        split
        · exact .leaf
        · exact ih ((pappE_I k _ hx).trans he) ((pappE_I k _ h2).trans he)

/-- In the least fixed point, `S I I` applied to itself diverges. -/
theorem papp_sii : ∀ n, papp n siiPT siiPT = bot := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Le.bot_right
    show Le (papp (n + 1) (fork (stem iPT) iPT) siiPT) bot
    simp only [papp]
    rw [← ih]
    exact papp_mono n n (Nat.le_refl n) (papp_I n _ (Le.refl _)) (papp_I n _ (Le.refl _))

/-- The new approximate application is monotone in the fuel and in both
arguments. The extra clause is harmless because `S I I` is a total partial
tree, hence maximal, and below it the old clauses give at most a leaf. -/
theorem pappE_mono : ∀ (n m : Nat) {d d' e e' : PT}, n ≤ m → Le d d' → Le e e' →
    Le (pappE n d e) (pappE m d' e') := by
  intro n
  induction n with
  | zero => intro m d d' e e' _ _ _; simp only [pappE]; exact .bot _
  | succ n ih =>
    intro m d d' e e' hnm hd he
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hnm' : n ≤ m := by omega
    by_cases hs : d' = siiPT ∧ e' = siiPT
    · obtain ⟨rfl, rfl⟩ := hs
      rw [pappE_sii]
      exact pappE_sii_le (n + 1) hd he
    · have hs' : ¬ (d = siiPT ∧ e = siiPT) := by
        rintro ⟨rfl, rfl⟩
        exact hs ⟨eq_of_total_le siiPT_total hd, eq_of_total_le siiPT_total he⟩
      cases hd with
      | bot _ => simp only [pappE]; exact .bot _
      | leaf => simp only [pappE]; exact .stem he
      | stem h => simp only [pappE]; exact .fork h he
      | fork hp hy =>
        cases hp with
        | bot _ => simp only [pappE]; exact .bot _
        | leaf => simp only [pappE]; exact hy
        | stem hx =>
          simp only [pappE, hs, hs', ↓reduceIte]
          exact ih m hnm' (ih m hnm' hx he) (ih m hnm' hy he)
        | fork hw hx =>
          cases he with
          | bot _ => simp only [pappE]; exact .bot _
          | leaf => simp only [pappE]; exact hw
          | stem hu => simp only [pappE]; exact ih m hnm' hx hu
          | fork hu hv => simp only [pappE]; exact ih m hnm' (ih m hnm' hy hu) hv

def appMemE (I J : PT → Prop) (d : PT) : Prop :=
  ∃ n a b, I a ∧ J b ∧ Le d (pappE n a b)

theorem appMemE_ideal {I J : PT → Prop} (hI : IsIdeal I) (hJ : IsIdeal J) :
    IsIdeal (appMemE I J) where
  bot := ⟨0, .bot, .bot, hI.bot, hJ.bot, .bot _⟩
  down := by
    rintro d e hle ⟨n, a, b, ha, hb, h⟩
    exact ⟨n, a, b, ha, hb, hle.trans h⟩
  dir := by
    rintro d e ⟨n, a, b, ha, hb, h⟩ ⟨m, a', b', ha', hb', h'⟩
    obtain ⟨a'', ha'', h1, h2⟩ := hI.dir ha ha'
    obtain ⟨b'', hb'', h3, h4⟩ := hJ.dir hb hb'
    refine ⟨pappE (n + m) a'' b'', ⟨n + m, a'', b'', ha'', hb'', Le.refl _⟩, ?_, ?_⟩
    · exact h.trans (pappE_mono n (n + m) (by omega) h1 h3)
    · exact h'.trans (pappE_mono m (n + m) (by omega) h2 h4)

end PT

namespace Lazy
open PT

/-- The new application on lazy trees: the union of the new approximants. -/
def appE (I J : Lazy) : Lazy := ⟨appMemE I.mem J.mem, appMemE_ideal I.ideal J.ideal⟩

theorem appE_leaf (J : Lazy) : appE leaf J = stem J := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; trivial
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; trivial
      | leaf =>
        simp only [pappE] at hle
        cases hle with
        | bot _ => trivial
        | stem h => exact J.ideal.down h hb
      | stem _ => exact False.elim ha
      | fork _ _ => exact False.elim ha
  · intro h
    cases d with
    | bot => exact (appE leaf J).ideal.bot
    | leaf => exact False.elim h
    | stem a => exact ⟨0 + 1, .leaf, a, trivial, h, by simp only [pappE]; exact Le.refl _⟩
    | fork _ _ => exact False.elim h

theorem appE_stem (I J : Lazy) : appE (stem I) J = fork I J := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; trivial
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; trivial
      | leaf => exact False.elim ha
      | stem a' =>
        simp only [pappE] at hle
        cases hle with
        | bot _ => trivial
        | fork h1 h2 => exact ⟨I.ideal.down h1 ha, J.ideal.down h2 hb⟩
      | fork _ _ => exact False.elim ha
  · intro h
    cases d with
    | bot => exact (appE (stem I) J).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork a b =>
      exact ⟨0 + 1, .stem a, b, h.1, h.2, by simp only [pappE]; exact Le.refl _⟩

theorem appE_K (Y Z : Lazy) : appE (fork leaf Y) Z = Y := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; exact Y.ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; exact Y.ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [pappE] at hle; cases hle; exact Y.ideal.bot
        | leaf => simp only [pappE] at hle; exact Y.ideal.down hle ha.2
        | stem _ => exact False.elim ha.1
        | fork _ _ => exact False.elim ha.1
  · intro h
    exact ⟨0 + 1, .fork .leaf d, .bot, ⟨trivial, h⟩, Z.ideal.bot,
      by simp only [pappE]; exact Le.refl _⟩

theorem appE_S (X Y Z : Lazy) :
    appE (fork (stem X) Y) Z = appE (appE X Z) (appE Y Z) := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
        | leaf => exact False.elim ha.1
        | stem x =>
          simp only [pappE] at hle
          split at hle
          · rename_i hs
            obtain ⟨hs1, rfl⟩ := hs
            simp only [siiPT, fork.injEq, stem.injEq] at hs1
            obtain ⟨rfl, rfl⟩ := hs1
            refine (appE _ _).ideal.down hle ⟨1, siiPT, siiPT, ?_, ?_, ?_⟩
            · exact ⟨2, iPT, siiPT, ha.1, hb, by rw [pappE_iPT_sii]; exact Le.refl _⟩
            · exact ⟨2, iPT, siiPT, ha.2, hb, by rw [pappE_iPT_sii]; exact Le.refl _⟩
            · rw [pappE_sii]; exact Le.refl _
          · exact ⟨n, pappE n x b, pappE n y b, ⟨n, x, b, ha.1, hb, Le.refl _⟩,
              ⟨n, y, b, ha.2, hb, Le.refl _⟩, hle⟩
        | fork _ _ => exact False.elim ha.1
  · rintro ⟨n, a, b, ⟨n1, x, z1, hx, hz1, h1⟩, ⟨n2, y, z2, hy, hz2, h2⟩, hle⟩
    obtain ⟨z, hz, hz1', hz2'⟩ := Z.ideal.dir hz1 hz2
    refine ⟨(n + n1 + n2) + 1, .fork (.stem x) y, z, ⟨hx, hy⟩, hz, ?_⟩
    simp only [pappE]
    split
    · rename_i hs
      obtain ⟨hs1, rfl⟩ := hs
      simp only [siiPT, fork.injEq, stem.injEq] at hs1
      obtain ⟨rfl, rfl⟩ := hs1
      exact hle.trans (pappE_sii_le n
        (h1.trans ((pappE_I n1 z1 (Le.refl _)).trans hz1'))
        (h2.trans ((pappE_I n2 z2 (Le.refl _)).trans hz2')))
    · exact hle.trans (pappE_mono n (n + n1 + n2) (by omega)
        (h1.trans (pappE_mono n1 (n + n1 + n2) (by omega) (Le.refl x) hz1'))
        (h2.trans (pappE_mono n2 (n + n1 + n2) (by omega) (Le.refl y) hz2')))

theorem appE_tl (W X Y : Lazy) : appE (fork (fork W X) Y) leaf = W := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; exact W.ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; exact W.ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [pappE] at hle; cases hle; exact W.ideal.bot
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork w x =>
          cases b with
          | bot => simp only [pappE] at hle; cases hle; exact W.ideal.bot
          | leaf => simp only [pappE] at hle; exact W.ideal.down hle ha.1.1
          | stem _ => exact False.elim hb
          | fork _ _ => exact False.elim hb
  · intro h
    exact ⟨0 + 1, .fork (.fork d .bot) .bot, .leaf, ⟨⟨h, X.ideal.bot⟩, Y.ideal.bot⟩,
      trivial, by simp only [pappE]; exact Le.refl _⟩

theorem appE_ts (W X Y U : Lazy) : appE (fork (fork W X) Y) (stem U) = appE X U := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork w x =>
          cases b with
          | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
          | leaf => exact False.elim hb
          | stem u => simp only [pappE] at hle; exact ⟨n, x, u, ha.1.2, hb, hle⟩
          | fork _ _ => exact False.elim hb
  · rintro ⟨n, x, u, hx, hu, hle⟩
    exact ⟨n + 1, .fork (.fork .bot x) .bot, .stem u, ⟨⟨W.ideal.bot, hx⟩, Y.ideal.bot⟩,
      hu, by simp only [pappE]; exact hle⟩

theorem appE_tf (W X Y U V : Lazy) :
    appE (fork (fork W X) Y) (fork U V) = appE (appE Y U) V := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork w x =>
          cases b with
          | bot => simp only [pappE] at hle; cases hle; exact (appE _ _).ideal.bot
          | leaf => exact False.elim hb
          | stem _ => exact False.elim hb
          | fork u v =>
            simp only [pappE] at hle
            exact ⟨n, pappE n y u, v, ⟨n, y, u, ha.2, hb.1, Le.refl _⟩, hb.2, hle⟩
  · rintro ⟨n, a, v, ⟨m, y, u, hy, hu, h1⟩, hv, hle⟩
    refine ⟨(n + m) + 1, .fork (.fork .bot .bot) y, .fork u v,
      ⟨⟨W.ideal.bot, X.ideal.bot⟩, hy⟩, ⟨hu, hv⟩, ?_⟩
    simp only [pappE]
    exact hle.trans (pappE_mono n (n + m) (by omega)
      (h1.trans (pappE_mono m (n + m) (by omega) (Le.refl y) (Le.refl u))) (Le.refl v))

theorem appE_bot (Z : Lazy) : appE bot Z = bot := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases a with
    | bot =>
      cases n with
      | zero => simp only [pappE] at hle; cases hle; trivial
      | succ n => simp only [pappE] at hle; cases hle; trivial
    | leaf => exact False.elim ha
    | stem _ => exact False.elim ha
    | fork _ _ => exact False.elim ha
  · intro h
    cases d with
    | bot => exact (appE bot Z).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

theorem appE_fork_bot (Y Z : Lazy) : appE (fork bot Y) Z = bot := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases n with
    | zero => simp only [pappE] at hle; cases hle; trivial
    | succ n =>
      cases a with
      | bot => simp only [pappE] at hle; cases hle; trivial
      | leaf => exact False.elim ha
      | stem _ => exact False.elim ha
      | fork p y =>
        cases p with
        | bot => simp only [pappE] at hle; cases hle; trivial
        | leaf => exact False.elim ha.1
        | stem _ => exact False.elim ha.1
        | fork _ _ => exact False.elim ha.1
  · intro h
    cases d with
    | bot => exact (appE _ Z).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

theorem appE_tri_bot (W X Y : Lazy) : appE (fork (fork W X) Y) bot = bot := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    cases b with
    | bot =>
      cases n with
      | zero => simp only [pappE] at hle; cases hle; trivial
      | succ n =>
        cases a with
        | bot => simp only [pappE] at hle; cases hle; trivial
        | leaf => exact False.elim ha
        | stem _ => exact False.elim ha
        | fork p y =>
          cases p with
          | bot => simp only [pappE] at hle; cases hle; trivial
          | leaf => exact False.elim ha.1
          | stem _ => exact False.elim ha.1
          | fork _ _ => simp only [pappE] at hle; cases hle; trivial
    | leaf => exact False.elim hb
    | stem _ => exact False.elim hb
    | fork _ _ => exact False.elim hb
  · intro h
    cases d with
    | bot => exact (appE _ bot).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

/-- **Lazy trees with the new application form a tree-reflexive object**, with
the same structure maps as `Lazy.treeReflexive`. -/
noncomputable def easyReflexive : TreeReflexive Lazy where
  c := c
  d := d
  dc := d_c
  app := appE
  app_eq := by
    intro a z
    obtain ⟨s, rfl⟩ := c_surjective a
    rw [d_c]
    cases s with
    | bot => exact appE_bot z
    | leaf => exact appE_leaf z
    | stem u => exact appE_stem u z
    | fork p y =>
      obtain ⟨sp, rfl⟩ := c_surjective p
      simp only [d_c]
      cases sp with
      | bot => exact appE_fork_bot y z
      | leaf => exact appE_K y z
      | stem x => exact appE_S x y z
      | fork w x =>
        obtain ⟨sz, rfl⟩ := c_surjective z
        simp only [d_c]
        cases sz with
        | bot => exact appE_tri_bot w x y
        | leaf => exact appE_tl w x y
        | stem u => exact appE_ts w x y u
        | fork u v => exact appE_tf w x y u v

theorem easyReflexive_surjective : Function.Surjective easyReflexive.c := c_surjective

/-- The lazy tree of `I`. -/
def iL : Lazy := fork (stem (stem leaf)) leaf
/-- The lazy tree of `S I I`. -/
def siiL : Lazy := fork (stem iL) iL

theorem mem_leaf_le {a : PT} (h : leaf.mem a) : Le a .leaf := by
  cases a with
  | bot => exact .bot _
  | leaf => exact .leaf
  | stem _ => exact False.elim h
  | fork _ _ => exact False.elim h

theorem mem_stem_le {I : Lazy} {t a : PT} (hI : ∀ b, I.mem b → Le b t)
    (h : (stem I).mem a) : Le a (.stem t) := by
  cases a with
  | bot => exact .bot _
  | leaf => exact False.elim h
  | stem a => exact .stem (hI a h)
  | fork _ _ => exact False.elim h

theorem mem_fork_le {I J : Lazy} {t s a : PT} (hI : ∀ b, I.mem b → Le b t)
    (hJ : ∀ b, J.mem b → Le b s) (h : (fork I J).mem a) : Le a (.fork t s) := by
  cases a with
  | bot => exact .bot _
  | leaf => exact False.elim h
  | stem _ => exact False.elim h
  | fork a b => exact .fork (hI a h.1) (hJ b h.2)

theorem mem_iL {a : PT} (h : iL.mem a) : Le a iPT :=
  mem_fork_le (fun _ hb => mem_stem_le (fun _ hc => mem_stem_le (fun _ => mem_leaf_le) hc) hb)
    (fun _ => mem_leaf_le) h

theorem mem_siiL {a : PT} (h : siiL.mem a) : Le a siiPT :=
  mem_fork_le (fun _ hb => mem_stem_le (fun _ => mem_iL) hb) (fun _ => mem_iL) h

theorem siiL_mem : siiL.mem siiPT := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- **With the new application, `S I I` applied to itself is a leaf.** -/
theorem appE_sii : appE siiL siiL = leaf := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    have h := hle.trans (pappE_sii_le n (mem_siiL ha) (mem_siiL hb))
    cases h with
    | bot => trivial
    | leaf => trivial
  · intro h
    cases d with
    | bot => exact (appE siiL siiL).ideal.bot
    | leaf => exact ⟨1, siiPT, siiPT, siiL_mem, siiL_mem, by rw [pappE_sii]; exact Le.refl _⟩
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

/-- With the least application, `S I I` applied to itself is `⊥`. -/
theorem app_sii : app siiL siiL = bot := by
  apply ext
  intro d
  constructor
  · rintro ⟨n, a, b, ha, hb, hle⟩
    have h := hle.trans (papp_mono n n (Nat.le_refl n) (mem_siiL ha) (mem_siiL hb))
    rw [papp_sii] at h
    cases h
    trivial
  · intro h
    cases d with
    | bot => exact (app siiL siiL).ideal.bot
    | leaf => exact False.elim h
    | stem _ => exact False.elim h
    | fork _ _ => exact False.elim h

/-- **Application on a tree-reflexive object is not determined by `c` and `d`.**
The lazy trees carry two tree-reflexive structures with the same structure maps
and different applications. -/
theorem appE_ne_app : easyReflexive.app ≠ treeReflexive.app := by
  intro h
  have e : appE siiL siiL = app siiL siiL := congrFun (congrFun h siiL) siiL
  rw [appE_sii, app_sii] at e
  have h1 : leaf.mem .leaf := trivial
  rw [e] at h1
  exact h1

end Lazy

namespace Tm
open TreeAlgebra
variable {α : Type u}

/-- `S I I` as a term. -/
def siiT : Tm α := sT iT iT

theorem easy_interp_iT (ρ : α → Lazy.easyReflexive.Carrier) :
    interp ρ (iT : Tm α) = (Lazy.iL : Lazy.easyReflexive.Carrier) := by
  show Lazy.appE (Lazy.appE Lazy.leaf (Lazy.appE Lazy.leaf (Lazy.appE Lazy.leaf Lazy.leaf)))
    Lazy.leaf = Lazy.iL
  rw [Lazy.appE_leaf, Lazy.appE_leaf, Lazy.appE_leaf, Lazy.appE_stem]
  rfl

theorem easy_interp_sii (ρ : α → Lazy.easyReflexive.Carrier) :
    interp ρ (siiT : Tm α) = (Lazy.siiL : Lazy.easyReflexive.Carrier) := by
  show Lazy.appE (Lazy.appE Lazy.leaf (Lazy.appE Lazy.leaf
    (interp (A := Lazy.easyReflexive.Carrier) ρ iT))) (interp (A := Lazy.easyReflexive.Carrier) ρ iT)
    = Lazy.siiL
  rw [easy_interp_iT, Lazy.appE_leaf, Lazy.appE_leaf, Lazy.appE_stem]
  rfl

theorem easy_interp_sii_sii (ρ : α → Lazy.easyReflexive.Carrier) :
    interp ρ (siiT ∙ siiT : Tm α) = (Lazy.leaf : Lazy.easyReflexive.Carrier) := by
  show interp ρ siiT ⬝ interp ρ siiT = _
  rw [easy_interp_sii]
  exact Lazy.appE_sii

theorem easy_interp_omega (ρ : α → Lazy.easyReflexive.Carrier) :
    interp ρ (omega : Tm α) = (Lazy.bot : Lazy.easyReflexive.Carrier) := by
  rw [interp_omega]
  have e := Lazy.easyReflexive.cC_dC_of_surjective Lazy.easyReflexive_surjective (fix swap)
  rw [Lazy.easyReflexive.d_fix_swap] at e
  exact e.symm

theorem sem_sii_le (n : Nat) : PT.Le (sem n (siiT : Tm α)) PT.siiPT := by
  cases n with
  | zero => exact .bot _
  | succ n => simp only [siiT, sT, iT, sem, PT.papp]; exact PT.Le.refl _

/-- `S I I` applied to itself has no head normal form. -/
theorem sii_not_hnf : ¬ HNF (siiT ∙ siiT : Tm α) := by
  intro h
  obtain ⟨n, hn⟩ := (sem_ne_bot_iff _).mpr h
  apply hn
  apply PT.Le.bot_right
  show PT.Le (PT.papp n (sem n siiT) (sem n siiT)) .bot
  rw [← PT.papp_sii n]
  exact PT.papp_mono n n (Nat.le_refl n) (sem_sii_le n) (sem_sii_le n)

/-- **The theory of a bijective tree-reflexive object need not be sensible.**
In `Lazy.easyReflexive`, whose structure map is a bijection, `S I I (S I I)` is
a leaf while `Ω` is `⊥`; both terms lack a head normal form, and the lazy-tree
theory identifies them. -/
theorem easy_not_sensible :
    Function.Surjective Lazy.easyReflexive.c
    ∧ Holds Lazy.easyReflexive.Carrier (siiT ∙ siiT : Tm Empty) L
    ∧ ¬ HNF (siiT ∙ siiT : Tm Empty) ∧ ¬ HNF (omega : Tm Empty)
    ∧ ¬ Holds Lazy.easyReflexive.Carrier (siiT ∙ siiT : Tm Empty) omega
    ∧ BTeq (siiT ∙ siiT : Tm Empty) omega := by
  refine ⟨Lazy.easyReflexive_surjective, fun ρ => easy_interp_sii_sii ρ, sii_not_hnf,
    omega_not_hnf, fun h => ?_, bteq_of_not_hnf sii_not_hnf omega_not_hnf⟩
  have e := h nofun
  rw [easy_interp_sii_sii, easy_interp_omega] at e
  have h1 : Lazy.leaf.mem .leaf := trivial
  rw [show Lazy.leaf = Lazy.bot from e] at h1
  exact h1

/-- Consequently the equation `S I I (S I I) = △` is consistent with the five
rules: it belongs to a consistent theory of closed terms with a bottom. -/
theorem sii_consistent :
    ∃ T : Theory Empty, T.rel (siiT ∙ siiT) L ∧ ¬ T.rel L (L ∙ L)
      ∧ ¬ T.rel (siiT ∙ siiT) omega ∧ ∃ b : T.Model, IsBottom b ∧
        ∀ x : T.Model, ¬ Factorable x → x = b := by
  obtain ⟨_, h1, _, _, h2, _⟩ := easy_not_sensible
  refine ⟨thy Lazy.easyReflexive.Carrier, h1, fun h => ?_, h2, ?_⟩
  · have e := h nofun
    have e' : Lazy.easyReflexive.c .leaf = Lazy.easyReflexive.c (.stem (Lazy.easyReflexive.c .leaf)) :=
      e.trans (TreeReflexive.stem_eq _ _)
    cases Lazy.easyReflexive.cC_injective e'
  · exact (closed_bijective_iff _).mp
      ⟨Lazy, Lazy.easyReflexive, Lazy.easyReflexive_surjective, fun _ _ => Iff.rfl⟩

end Tm

end TreeCalculus

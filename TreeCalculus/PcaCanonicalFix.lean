/-
# Delayed recursion using only forward combinatory completeness

**pcn14Fix_app**, **pcn14Fix_unfold** construct the delayed fixed point
Zf and its forward unfolding rule in an arbitrary weak PCA.
**pcn14Rec_spec** specializes this rule to a two-variable expression.
**pcn14If_true**, **pcn14If_false** evaluate a delayed conditional without
requiring evaluation of its unused branch.

Not proved here. These rules assert preservation of defined computations,
not reflection of convergence. Partial-recursive representability and the
uniform initiality comparisons are proved in later modules.
-/
import TreeCalculus.PcaCanonicalNum

namespace TreeCalculus

def pcn14FixBody (P : Pk1Pca) : Pk1Tm P.A (Option (Option (Option Empty))) :=
  .app (.app (.var (some none))
    (.app (.app (.var (some (some none))) (.var (some (some none))))
      (.var (some none)))) (.var none)

noncomputable def pcn14FixU (P : Pk1Pca) : P.A :=
  pcn14Lam P (pcn14Empty P) (pk1Lam P.k P.s (pk1Lam P.k P.s (pcn14FixBody P)))

noncomputable def pcn14FixU1 (P : Pk1Pca) (x : P.A) : P.A :=
  pcn14Lam P (pk1Ext (pcn14Empty P) x) (pk1Lam P.k P.s (pcn14FixBody P))

noncomputable def pcn14Fix (P : Pk1Pca) (f : P.A) : P.A :=
  pcn14Lam P (pk1Ext (pk1Ext (pcn14Empty P) (pcn14FixU P)) f) (pcn14FixBody P)

theorem pcn14FixU_app (P : Pk1Pca) (x : P.A) :
    P.app (pcn14FixU P) x (pcn14FixU1 P x) :=
  pcn14Lam_spec P (pcn14Lam_ev P _ _)

theorem pcn14Fix_app (P : Pk1Pca) (f : P.A) :
    P.app (pcn14FixU1 P (pcn14FixU P)) f (pcn14Fix P f) :=
  pcn14Lam_spec P (pcn14Lam_ev P _ _)

theorem pcn14Fix_unfold (P : Pk1Pca) (f x fx r : P.A)
    (hf : P.app f (pcn14Fix P f) fx) (hx : P.app fx x r) :
    P.app (pcn14Fix P f) x r :=
  pcn14Lam_spec P
    (.app (.app (.var (some none))
      (.app (.app (.var (some (some none))) (.var (some (some none)))
        (pcn14FixU_app P _)) (.var (some none)) (pcn14Fix_app P f)) hf)
      (.var none) hx)

noncomputable def pcn14Rec (P : Pk1Pca)
    (t : Pk1Tm P.A (Option (Option Empty))) : P.A :=
  pcn14Fix P (pcn14Lam P (pcn14Empty P) (pk1Lam P.k P.s t))

theorem pcn14Rec_spec (P : Pk1Pca)
    (t : Pk1Tm P.A (Option (Option Empty))) {x r : P.A}
    (h : Pk1Ev P (pk1Ext (pk1Ext (pcn14Empty P) (pcn14Rec P t)) x) t r) :
    P.app (pcn14Rec P t) x r :=
  pcn14Fix_unfold P _ x _ r
    (pcn14Lam_spec P (pcn14Lam_ev P _ _)) (pcn14Lam_spec P h)

def pcn14Lift {X V : Type} : Pk1Tm X V → Pk1Tm X (Option V)
  | .var v => .var (some v)
  | .const a => .const a
  | .app t u => .app (pcn14Lift t) (pcn14Lift u)

theorem pcn14Lift_ev (P : Pk1Pca) {V : Type} {ρ : V → P.A} {x r : P.A}
    {t : Pk1Tm P.A V} (h : Pk1Ev P ρ t r) :
    Pk1Ev P (pk1Ext ρ x) (pcn14Lift t) r := by
  induction h with
  | var v => exact .var (some v)
  | const a => exact .const a
  | app ht hu ha iht ihu => exact .app iht ihu ha

/-- Both branches are abstracted before the Boolean chooses one. -/
noncomputable def pcn14If (P : Pk1Pca) {V : Type}
    (c t u : Pk1Tm P.A V) : Pk1Tm P.A V :=
  .app (.app (.app c (pk1Lam P.k P.s (pcn14Lift t)))
    (pk1Lam P.k P.s (pcn14Lift u))) (.const P.iE)

theorem pcn14If_true (P : Pk1Pca) {V : Type} {ρ : V → P.A}
    {c t u : Pk1Tm P.A V} {r : P.A}
    (hc : Pk1Ev P ρ c P.k) (ht : Pk1Ev P ρ t r) :
    Pk1Ev P ρ (pcn14If P c t u) r :=
  .app (.app (.app hc (pcn14Lam_ev P ρ _) (P.kv_app _))
    (pcn14Lam_ev P ρ _) (P.kv_app2 _ _)) (.const _)
    (pcn14Lam_spec P (pcn14Lift_ev P ht))

theorem pcn14If_false (P : Pk1Pca) {V : Type} {ρ : V → P.A}
    {c t u : Pk1Tm P.A V} {r : P.A}
    (hc : Pk1Ev P ρ c P.ffE) (hu : Pk1Ev P ρ u r) :
    Pk1Ev P ρ (pcn14If P c t u) r :=
  .app (.app (.app hc (pcn14Lam_ev P ρ _) (P.kv_app2 _ _))
    (pcn14Lam_ev P ρ _) (P.iE_app _)) (.const _)
    (pcn14Lam_spec P (pcn14Lift_ev P hu))

end TreeCalculus

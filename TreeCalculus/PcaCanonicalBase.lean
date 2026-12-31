/-
# Deterministic abstraction in a weak PCA

**pcn14Lam_ev**, **pcn14Lam_spec** provide named values of bracket
abstractions, with their actual term evaluations and forward application
rule. **pcn14Ev_det** records determinacy of expression evaluation.

Not proved here. Numerals, recursive representability, and the initiality
of K1 are constructed in subsequent modules. No reflection of undefinedness
or strengthening of the weak S axiom is used.
-/
import TreeCalculus.PcaK1More

namespace TreeCalculus

theorem pcn14Ev_det {P : Pk1Pca} {V : Type} {ρ : V → P.A}
    {t : Pk1Tm P.A V} {a b : P.A}
    (h : Pk1Ev P ρ t a) (h' : Pk1Ev P ρ t b) : a = b := by
  induction h generalizing b with
  | var => cases h'; rfl
  | const => cases h'; rfl
  | app ht hu ha iht ihu =>
    cases h' with
    | app ht' hu' ha' =>
      have et := iht ht'
      have eu := ihu hu'
      subst_vars
      exact P.det ha ha'

noncomputable def pcn14S1 (P : Pk1Pca) (a : P.A) : P.A :=
  Classical.choose (P.s_ax a P.iE)

theorem pcn14S1_app (P : Pk1Pca) (a : P.A) :
    P.app P.s a (pcn14S1 P a) :=
  (Classical.choose_spec (Classical.choose_spec (P.s_ax a P.iE))).1

theorem pcn14ExistsS2 (P : Pk1Pca) (a b : P.A) :
    ∃ sab, P.app (pcn14S1 P a) b sab ∧
      ∀ c ac bc r, P.app a c ac → P.app b c bc → P.app ac bc r → P.app sab c r := by
  obtain ⟨sa, sab, hs, hb, hc⟩ := P.s_ax a b
  have e := P.det hs (pcn14S1_app P a)
  subst sa
  exact ⟨sab, hb, hc⟩

noncomputable def pcn14S2 (P : Pk1Pca) (a b : P.A) : P.A :=
  Classical.choose (pcn14ExistsS2 P a b)

theorem pcn14S2_app (P : Pk1Pca) (a b : P.A) :
    P.app (pcn14S1 P a) b (pcn14S2 P a b) :=
  (Classical.choose_spec (pcn14ExistsS2 P a b)).1

theorem pcn14S2_spec (P : Pk1Pca) (a b c ac bc r : P.A)
    (ha : P.app a c ac) (hb : P.app b c bc) (hr : P.app ac bc r) :
    P.app (pcn14S2 P a b) c r :=
  (Classical.choose_spec (pcn14ExistsS2 P a b)).2 c ac bc r ha hb hr

/-- The actual value of the specified SK bracket abstraction. -/
noncomputable def pcn14Lam (P : Pk1Pca) {V : Type} (ρ : V → P.A) :
    Pk1Tm P.A (Option V) → P.A
  | .var none => pcn14S2 P P.k P.k
  | .var (some v) => P.kv (ρ v)
  | .const a => P.kv a
  | .app t u => pcn14S2 P (pcn14Lam P ρ t) (pcn14Lam P ρ u)

theorem pcn14Lam_ev (P : Pk1Pca) {V : Type} (ρ : V → P.A) :
    ∀ t : Pk1Tm P.A (Option V),
      Pk1Ev P ρ (pk1Lam P.k P.s t) (pcn14Lam P ρ t)
  | .var none =>
    .app (.app (.const _) (.const _) (pcn14S1_app P _))
      (.const _) (pcn14S2_app P _ _)
  | .var (some v) => .app (.const _) (.var v) (P.kv_app _)
  | .const a => .app (.const _) (.const _) (P.kv_app a)
  | .app t u =>
    .app (.app (.const _) (pcn14Lam_ev P ρ t) (pcn14S1_app P _))
      (pcn14Lam_ev P ρ u) (pcn14S2_app P _ _)

theorem pcn14Lam_spec (P : Pk1Pca) {V : Type} {ρ : V → P.A}
    {t : Pk1Tm P.A (Option V)} {v r : P.A}
    (h : Pk1Ev P (pk1Ext ρ v) t r) : P.app (pcn14Lam P ρ t) v r := by
  obtain ⟨f, hf, hs⟩ := pk1Lam_spec P ρ t
  have e := pcn14Ev_det hf (pcn14Lam_ev P ρ t)
  exact e ▸ hs v r h

def pcn14Empty (P : Pk1Pca) : Empty → P.A := fun e => e.elim

end TreeCalculus

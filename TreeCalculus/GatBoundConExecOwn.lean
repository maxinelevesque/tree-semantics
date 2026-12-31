/-
# A separate checker with evaluation-shaped own boxes

The checker in this module extends the frozen `gbsChk`; original `gpwBx`
still has its original S₁ meaning under `gpwTrue gpbAx`. Own boxes are
literal evaluation sentences about a separately named own search program.
The own code parameter is explicit until the computable self-application
wrapper ties it to that program's actual tree.

Own necessitation checks an actual supplied certificate. Own reflection
checks the strict inequality between its reflected grade and its surrounding
certificate size. Consequently its soundness proof may recurse only on
strictly smaller checked costs. Certificate grade, binary numeral size and
execution time remain separate quantities.

**`gbe14OwnChk_of_R`**, **`gbe14OwnR_of_chk`** identify the executable checker
with its literal certificate rules. **`gbe14OwnRefl_prv`** charges
`k + |N k| + |φ| + 9`: the dedicated rule checks its strict cost guard by
comparison and stores unary padding. This is a new primitive certificate
form; it does not reduce the unchanged frozen `gbsRefl` price
`|φ| + 8510*k + 2*B k + 39043`. **`gbe14OwnSound_of_search`** proves soundness
from exact own-search adequacy and boolean totality; the compiled fixed
point discharges those two hypotheses in `GatBoundConExecOwnProg`.

Not proved here. The frozen-extension box is not a box for this checker;
no transfer of old checker soundness by implication monotonicity is used.
-/
import TreeCalculus.GatBoundConExecCong

namespace TreeCalculus
namespace Gat

/-- Evaluation-shaped box with an explicit literal search-code parameter. -/
def gbe14OwnQ (S kN φ : Tree) : Tree := gpwEv S (.fork kN φ) Tree.tt

/-- Own quoted necessitation, using an old-invalid tag distinct from frozen tags. -/
def gbe14OwnNec (kN p : Tree) : Tree :=
  .fork (.fork .leaf (Tree.num 1)) (.fork kN p)

/-- Own guarded reflection, with explicit certificate padding `w`. -/
def gbe14OwnRefl (kN φ w : Tree) : Tree :=
  .fork (.fork .leaf (Tree.num 2)) (.fork kN (.fork φ w))

/-- Own necessitation's conclusion and exact certificate size. -/
def gbe14OwnNecC (S t : Tree) : Tree → Option (Tree × Nat) → Option (Tree × Nat)
  | kN, some (φ,c) =>
    if c ≤ gpwVal kN then some (gbe14OwnQ S kN φ, t.size) else none
  | _, none => none

/-- Strict cost guard; a binary numeral alone cannot pay for reflection. -/
def gbe14OwnReflC (S t : Tree) : Tree → Option (Tree × Nat)
  | .fork kN (.fork φ _) =>
    if gpwVal kN < t.size then some (gpwImp (gbe14OwnQ S kN φ) φ, t.size) else none
  | _ => none

/-- A finite, checked own-modal law scheme. -/
def gbe14OwnLawC (S t : Tree) : Tree → Option (Tree × Nat)
  | .fork .leaf (.fork a (.fork b φ)) =>
    if gpwVal a ≤ gpwVal b then
      some (gpwImp (gbe14OwnQ S a φ) (gbe14OwnQ S b φ),t.size) else none
  | .fork (.stem .leaf) (.fork a (.fork b (.fork c (.fork φ ψ)))) =>
    if gpwVal a + gpwVal b + 5 ≤ gpwVal c then
      some (gpwImp (gbe14OwnQ S a (gpwImp φ ψ))
        (gpwImp (gbe14OwnQ S b φ) (gbe14OwnQ S c ψ)),t.size) else none
  | .fork (.stem (.stem .leaf)) (.fork a (.fork e φ)) =>
    if gpwVal a + a.size + 6 ≤ gpwVal e then
      some (gpwImp (gbe14OwnQ S a φ) (gbe14OwnQ S e (gbe14OwnQ S a φ)),t.size) else none
  | _ => none

def gbe14OwnLaw (payload : Tree) : Tree := .fork (.fork .leaf (Tree.num 3)) payload

theorem gbe14OwnLawC_cost {S t pl φ : Tree} {c : Nat}
    (h : gbe14OwnLawC S t pl = some (φ,c)) : c = t.size := by
  unfold gbe14OwnLawC at h
  split at h <;> first
  | contradiction
  | (split at h <;> simp_all)

/-- Negative own-search reflection, whose soundness requires boolean totality. -/
def gbe14OwnR3C (S t : Tree) : Tree → Option (Tree × Nat)
  | .fork kN φ => some (gpwImp (gpwImp (gbe14OwnQ S kN φ) .leaf)
      (gpwEv S (.fork kN φ) Tree.ff),t.size)
  | _ => none

def gbe14OwnR3P (pl : Tree) : Tree := .fork (.fork .leaf (Tree.num 5)) pl

theorem gbe14OwnR3_cost {S t pl φ : Tree} {c : Nat}
    (h : gbe14OwnR3C S t pl = some (φ,c)) : c = t.size := by
  cases pl <;> simp_all [gbe14OwnR3C]

theorem gbe14OwnR3_sound (S : Tree)
    (hT : ∀ q, Tree.Eval S q Tree.tt ∨ Tree.Eval S q Tree.ff)
    (t pl φ : Tree) (h : gbe14OwnR3C S t pl = some (φ,t.size)) : gpwTrue gpbAx φ := by
  cases pl with
  | leaf => simp [gbe14OwnR3C] at h
  | stem p => simp [gbe14OwnR3C] at h
  | fork kN ψ =>
    simp only [gbe14OwnR3C,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,_⟩ := h
    intro hn
    rcases hT (.fork kN ψ) with ht | hf
    · exact False.elim (hn (Tree.eval_iff_ap.1 ht))
    · exact Tree.eval_iff_ap.1 hf

/-- The own checker is a finite structural recursion for every literal `S`. -/
def gbe14OwnChk (S : Tree) : Tree → Option (Tree × Nat)
  | .fork tag pl =>
    if tag = .fork .leaf .leaf then
      match pl with
      | .fork p q => gpwMPC (gbe14OwnChk S p) (gbe14OwnChk S q)
      | _ => none
    else if tag = .fork .leaf (Tree.num 1) then
      match pl with
      | .fork kN p => gbe14OwnNecC S (.fork tag pl) kN (gbe14OwnChk S p)
      | _ => none
    else if tag = .fork .leaf (Tree.num 2) then gbe14OwnReflC S (.fork tag pl) pl
    else if tag = .fork .leaf (Tree.num 3) then gbe14OwnLawC S (.fork tag pl) pl
    else if tag = .fork .leaf (Tree.num 4) then gbe14OwnBcC S (.fork tag pl) pl
    else if tag = .fork .leaf (Tree.num 5) then gbe14OwnR3C S (.fork tag pl) pl
    else gbsChk (.fork tag pl)
  | t => gbsChk t

def gbe14OwnBcP (pl : Tree) : Tree := .fork (.fork .leaf (Tree.num 4)) pl

/-- The own inference rules; old proof trees are still accepted literally. -/
inductive gbe14OwnR (S : Tree) : Tree → Tree → Nat → Prop where
  | frozen {t φ c} : gbsChkR t φ c → gbe14OwnR S t φ c
  | mp {p q φ ψ a b} : gbe14OwnR S p (gpwImp φ ψ) a → gbe14OwnR S q φ b →
      gbe14OwnR S (gbsPMP p q) ψ (a+b+5)
  | nec {p φ c kN} : gbe14OwnR S p φ c → c ≤ gpwVal kN →
      gbe14OwnR S (gbe14OwnNec kN p) (gbe14OwnQ S kN φ) (gbe14OwnNec kN p).size
  | r3 {pl φ} : gbe14OwnR3C S (gbe14OwnR3P pl) pl = some (φ,(gbe14OwnR3P pl).size) →
      gbe14OwnR S (gbe14OwnR3P pl) φ (gbe14OwnR3P pl).size
  | bc {pl φ} : gbe14OwnBcC S (gbe14OwnBcP pl) pl = some (φ,(gbe14OwnBcP pl).size) →
      gbe14OwnR S (gbe14OwnBcP pl) φ (gbe14OwnBcP pl).size
  | law {pl φ} : gbe14OwnLawC S (gbe14OwnLaw pl) pl = some (φ,(gbe14OwnLaw pl).size) →
      gbe14OwnR S (gbe14OwnLaw pl) φ (gbe14OwnLaw pl).size
  | refl {kN φ w} : gpwVal kN < (gbe14OwnRefl kN φ w).size →
      gbe14OwnR S (gbe14OwnRefl kN φ w)
        (gpwImp (gbe14OwnQ S kN φ) φ) (gbe14OwnRefl kN φ w).size

/-- Checked proof costs are exact certificate sizes. -/
theorem gbe14OwnR_size {S t φ : Tree} {c : Nat} (h : gbe14OwnR S t φ c) : c = t.size := by
  induction h with
  | frozen h => exact gbsR_size h
  | mp _ _ ih1 ih2 => simp only [gbsPMP, Tree.size]; omega
  | nec => rfl
  | law => rfl
  | bc => rfl
  | r3 => rfl
  | refl => rfl

/-- None of the new tags intercepts an old checked certificate. -/
theorem gbe14OwnInclude_checked (S : Tree) {t φ : Tree} {c : Nat}
    (h : gbsChkR t φ c) : gbe14OwnChk S t = some (φ,c) := by
  induction h with
  | old h =>
    have hc := gbsInclude_checked h
    cases h <;> first
    | simpa [gbe14OwnChk, gbsChk, gpwPK, gpwPS, gpwPMP, gpwPRun, gpwPNec,
        gpwPBc, gpwPSeal, gpwPHyp, gpwPAx, Tree.num] using hc
    | simp [gpwNth] at *
  | mp _ _ ih1 ih2 => simp [gbsPMP, gbe14OwnChk, gpwMPC, gpwImp, ih1, ih2]
  | ax h => simp [gbsPAx, gbe14OwnChk, Tree.num, gbsChk, gpwAxC, h]

/-- The own rules are checked by the actual recursive checker. -/
theorem gbe14OwnChk_of_R {S t φ : Tree} {c : Nat} (h : gbe14OwnR S t φ c) :
    gbe14OwnChk S t = some (φ,c) := by
  induction h with
  | frozen h => exact gbe14OwnInclude_checked S h
  | mp _ _ ih1 ih2 => simp [gbsPMP, gbe14OwnChk, gpwMPC, gpwImp, ih1, ih2]
  | nec h hc ih => simp [gbe14OwnNec, gbe14OwnChk, Tree.num, gbe14OwnNecC, ih, hc]
  | r3 h =>
    unfold gbe14OwnR3P at *
    unfold gbe14OwnChk
    simpa [Tree.num] using h
  | bc h =>
    unfold gbe14OwnBcP at *
    unfold gbe14OwnChk
    simpa [Tree.num] using h
  | law h =>
    unfold gbe14OwnLaw at *
    unfold gbe14OwnChk
    simpa [Tree.num] using h
  | refl hc =>
    simp only [gbe14OwnRefl,Tree.num] at hc
    simp [gbe14OwnRefl,gbe14OwnChk,Tree.num,gbe14OwnReflC,hc]

/-- Every accepted own certificate has an explicit derivation. -/
theorem gbe14OwnR_of_chk (S t φ : Tree) (c : Nat)
    (h : gbe14OwnChk S t = some (φ,c)) : gbe14OwnR S t φ c := by
  cases t with
  | leaf => exact .frozen (gbsR_of_chk _ _ _ h)
  | stem t => exact .frozen (gbsR_of_chk _ _ _ h)
  | fork tag pl =>
    by_cases hm : tag = .fork .leaf .leaf
    · subst tag
      cases pl with
      | leaf => simp [gbe14OwnChk] at h
      | stem p => simp [gbe14OwnChk] at h
      | fork p q =>
        unfold gbe14OwnChk at h
        simp only [ite_true] at h
        obtain ⟨A,a,b,hp,hq,rfl⟩ := gpwMPC_inv h
        exact .mp (gbe14OwnR_of_chk S p _ _ hp) (gbe14OwnR_of_chk S q _ _ hq)
    · by_cases hn : tag = .fork .leaf (Tree.num 1)
      · subst tag
        cases pl with
        | leaf => simp [gbe14OwnChk, Tree.num] at h
        | stem p => simp [gbe14OwnChk, Tree.num] at h
        | fork kN p =>
          cases hp : gbe14OwnChk S p with
          | none => simp [gbe14OwnChk, Tree.num, gbe14OwnNecC, hp] at h
          | some result =>
            obtain ⟨ψ,d⟩ := result
            by_cases hd : d ≤ gpwVal kN
            · unfold gbe14OwnChk at h
              simp only [hm, ite_false, ite_true, gbe14OwnNecC,
                hp, hd, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              exact .nec (gbe14OwnR_of_chk S p _ _ hp) hd
            · simp [gbe14OwnChk, Tree.num, gbe14OwnNecC, hp, hd] at h
      · by_cases hr : tag = .fork .leaf (Tree.num 2)
        · subst tag
          cases pl with
          | leaf => simp [gbe14OwnChk, Tree.num, gbe14OwnReflC] at h
          | stem p => simp [gbe14OwnChk, Tree.num, gbe14OwnReflC] at h
          | fork kN pair =>
            cases pair with
            | leaf => simp [gbe14OwnChk, Tree.num, gbe14OwnReflC] at h
            | stem p => simp [gbe14OwnChk, Tree.num, gbe14OwnReflC] at h
            | fork ψ w =>
              by_cases hg : gpwVal kN < (gbe14OwnRefl kN ψ w).size
              · unfold gbe14OwnChk at h
                simp only [hm, hn, ite_false, ite_true, gbe14OwnReflC,
                  show gpwVal kN < (Tree.fork (Tree.fork .leaf (Tree.num 2))
                    (.fork kN (.fork ψ w))).size from hg,
                  ite_true, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl,rfl⟩ := h
                exact .refl hg
              · change ¬ gpwVal kN < (Tree.fork (Tree.fork .leaf (Tree.num 2))
                  (.fork kN (.fork ψ w))).size at hg
                unfold gbe14OwnChk at h
                simp only [hm,hn,ite_false,ite_true,gbe14OwnReflC,ite_eq_right hg] at h
                cases h
        · by_cases hl : tag = .fork .leaf (Tree.num 3)
          · subst tag
            unfold gbe14OwnChk at h
            simp only [hm,hn,hr,ite_false,ite_true] at h
            have hs : c = (gbe14OwnLaw pl).size := gbe14OwnLawC_cost h
            subst c
            exact .law h
          · by_cases hb : tag = .fork .leaf (Tree.num 4)
            · subst tag
              unfold gbe14OwnChk at h
              simp only [hm,hn,hr,hl,ite_false,ite_true] at h
              have hs : c = (gbe14OwnBcP pl).size := gbe14OwnBc_cost h
              subst c
              exact .bc h
            · by_cases hd : tag = .fork .leaf (Tree.num 5)
              · subst tag
                unfold gbe14OwnChk at h
                simp only [hm,hn,hr,hl,hb,ite_false,ite_true] at h
                have hs : c = (gbe14OwnR3P pl).size := gbe14OwnR3_cost h
                subst c
                exact .r3 h
              · apply gbe14OwnR.frozen
                apply gbsR_of_chk _ _ _
                unfold gbe14OwnChk at h
                simpa only [hm, hn, hr, hl, hb, hd, ite_false] using h
termination_by t.size
decreasing_by all_goals simp_all only [Tree.size] <;> omega

/-- Bounded own provability, with literal certificates. -/
def gbe14OwnPrv (S : Tree) (k : Nat) (φ : Tree) : Prop :=
  ∃ t c, gbe14OwnR S t φ c ∧ c ≤ k

theorem gbe14OwnPrv_mono {S φ : Tree} {k l : Nat} (h : k ≤ l) :
    gbe14OwnPrv S k φ → gbe14OwnPrv S l φ
  | ⟨t,c,ht,hc⟩ => ⟨t,c,ht,by omega⟩

theorem gbe14OwnInclude {S φ : Tree} {k : Nat} : gbsPrv k φ → gbe14OwnPrv S k φ
  | ⟨t,c,ht,hc⟩ => ⟨t,c,.frozen ht,hc⟩

/-- The separately named quoted own box. -/
def gbe14OwnBox (S : Tree) (k : Nat) (φ : Tree) : Tree := gbe14OwnQ S (gpwN k) φ

/-- Own consistency is distinct from the frozen original-S₁ sentence. -/
def gbe14OwnCon (S : Tree) (k : Nat) : Tree := gpwImp (gbe14OwnBox S k .leaf) .leaf

theorem gbe14OwnPrv_mp {S φ ψ : Tree} {a b : Nat}
    (h1 : gbe14OwnPrv S a (gpwImp φ ψ)) (h2 : gbe14OwnPrv S b φ) :
    gbe14OwnPrv S (a+b+5) ψ := by
  obtain ⟨p,c,hp,hc⟩ := h1
  obtain ⟨q,d,hq,hd⟩ := h2
  exact ⟨_,_,.mp hp hq,by omega⟩

/-- Necessitation boxes an actual own certificate, never an old S₁ box. -/
theorem gbe14OwnNec_prv {S φ : Tree} {m k : Nat}
    (h : gbe14OwnPrv S m φ) (hk : m ≤ k) :
    gbe14OwnPrv S (m + (gpwN k).size + 6) (gbe14OwnBox S k φ) := by
  obtain ⟨p,c,hp,hc⟩ := h
  refine ⟨_,_,.nec hp (by rw [gpwVal_N]; omega),?_⟩
  have hs := gbe14OwnR_size hp
  simp only [gbe14OwnNec,Tree.num,Tree.size]
  omega

/-- Reflection's checked strict guard is paid with explicit unary padding. -/
theorem gbe14OwnRefl_prv (S : Tree) (k : Nat) (φ : Tree) :
    gbe14OwnPrv S (k + (gpwN k).size + φ.size + 9)
      (gpwImp (gbe14OwnBox S k φ) φ) := by
  have hs : (gbe14OwnRefl (gpwN k) φ (Tree.num k)).size =
      k + (gpwN k).size + φ.size + 9 := by
    simp only [gbe14OwnRefl,Tree.size,gpwNum_size]
    omega
  refine ⟨_,_,.refl ?_,Nat.le_of_eq hs⟩
  rw [gpwVal_N,hs]
  omega

theorem gbe14OwnCon_prv (S : Tree) (k : Nat) :
    gbe14OwnPrv S (k + (gpwN k).size + 10) (gbe14OwnCon S k) := by
  exact gbe14OwnPrv_mono (by simp only [Tree.size]; omega) (gbe14OwnRefl_prv S k .leaf)

/-- Each modal law is justified by exact own-certificate transformations. -/
theorem gbe14OwnLaw_sound (S : Tree)
    (hS : ∀ kN φ, Tree.Eval S (.fork kN φ) Tree.tt ↔ gbe14OwnPrv S (gpwVal kN) φ)
    (t pl φ : Tree) (h : gbe14OwnLawC S t pl = some (φ,t.size)) : gpwTrue gpbAx φ := by
  have hQ : ∀ kN ψ, gpwTrue gpbAx (gbe14OwnQ S kN ψ) ↔ gbe14OwnPrv S (gpwVal kN) ψ := by
    intro kN ψ
    change (∃ n, Tree.ap n S (.fork kN ψ) = some Tree.tt) ↔ _
    rw [← Tree.eval_iff_ap,hS]
  unfold gbe14OwnLawC at h
  split at h
  · rename_i a b ψ
    split at h
    · rename_i hab
      cases h
      intro hp
      exact (hQ _ _).2 (gbe14OwnPrv_mono hab ((hQ _ _).1 hp))
    · contradiction
  · rename_i a b c ψ χ
    split at h
    · rename_i hab
      cases h
      intro hp hq
      exact (hQ _ _).2 (gbe14OwnPrv_mono hab
        (gbe14OwnPrv_mp ((hQ _ _).1 hp) ((hQ _ _).1 hq)))
    · contradiction
  · rename_i a e ψ
    split at h
    · rename_i hae
      cases h
      intro hp
      obtain ⟨p,c,hp,hc⟩ := (hQ _ _).1 hp
      apply (hQ _ _).2
      refine ⟨_,_,.nec hp hc,?_⟩
      have hs := gbe14OwnR_size hp
      simp only [gbe14OwnNec,Tree.size,Tree.num]
      omega
    · contradiction
  · contradiction

/-- The strict reflection guard permits a soundness induction once search adequacy is proved. -/
theorem gbe14OwnSound_of_search (S : Tree)
    (hS : ∀ kN φ, Tree.Eval S (.fork kN φ) Tree.tt ↔ gbe14OwnPrv S (gpwVal kN) φ)
    (hT : ∀ q, Tree.Eval S q Tree.tt ∨ Tree.Eval S q Tree.ff)
    {k : Nat} {φ : Tree} (hp : gbe14OwnPrv S k φ) : gpwTrue gpbAx φ := by
  have key : ∀ N, ∀ {t ψ c}, gbe14OwnR S t ψ c → c ≤ N → gpwTrue gpbAx ψ := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro t ψ c h hc
      cases h with
      | frozen h => exact gbsR_sound h
      | law h => exact gbe14OwnLaw_sound S hS _ _ _ h
      | bc h => exact gbe14OwnBc_sound S _ _ _ h
      | r3 h => exact gbe14OwnR3_sound S hT _ _ _ h
      | mp h1 h2 =>
        exact (ih _ (by omega) h1 (Nat.le_refl _)) (ih _ (by omega) h2 (Nat.le_refl _))
      | nec h hk =>
        exact Tree.eval_iff_ap.1 ((hS _ _).2 ⟨_,_,h,hk⟩)
      | @refl kN ψ w hg =>
        intro hb
        have he : Tree.Eval S (.fork kN ψ) Tree.tt := Tree.eval_iff_ap.2 hb
        obtain ⟨t',c',h',hc'⟩ := (hS _ _).1 he
        exact ih (gpwVal kN) (by omega) h' hc'
  obtain ⟨t,c,h,_⟩ := hp
  exact key c h (Nat.le_refl c)

end Gat
end TreeCalculus

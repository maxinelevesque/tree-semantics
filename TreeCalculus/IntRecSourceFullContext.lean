/-
# Full-ground equations and the exact permitted closing contexts

**`irs14FullCtx`** lists the allowed typed hole contexts; there is no box
or fix hole constructor anywhere in its grammar. **`irs14FullEq`** declares
unrestricted beta, box-beta, source fix, lazy products, Bool/Nat reductions,
closed-source AST comparison and the permitted congruence/symmetry/transitivity
rules. **`irs14FullObsEq_trans`** proves transitivity of Bool/Nat observations.
The proof-carrying context plugger is noncomputable; the source compiler is
independent of this semantic context construction.

Not proved here. Soundness of every equation is a separate theorem. This is
restricted observation, not unrestricted contextual equivalence or a claim
of categorical naturality.
-/
import TreeCalculus.IntRecSourceFullBeta
import TreeCalculus.IntRecSourceFullClosing

namespace TreeCalculus

open Tree

/-- Permitted contexts. The first judgement is that of the hole; the final
three indices give the judgement of the completed term. -/
inductive irs14FullCtx (Δ Γ : List irs14Ty) (A : irs14Ty) :
    List irs14Ty → List irs14Ty → irs14Ty → Type where
  | hole : irs14FullCtx Δ Γ A Δ Γ A
  | lam {D G : List irs14Ty} {B C : irs14Ty} :
      irs14FullCtx Δ Γ A D (B :: G) C → irs14FullCtx Δ Γ A D G (.arr B C)
  | appLeft {D G : List irs14Ty} {B C : irs14Ty} :
      irs14FullCtx Δ Γ A D G (.arr B C) → {N : irs14Tm} → irs14Has D G N B →
      irs14FullCtx Δ Γ A D G C
  | appRight {D G : List irs14Ty} {B C : irs14Ty} :
      {M : irs14Tm} → irs14Has D G M (.arr B C) → irs14FullCtx Δ Γ A D G B →
      irs14FullCtx Δ Γ A D G C
  | pairLeft {D G : List irs14Ty} {B C : irs14Ty} :
      irs14FullCtx Δ Γ A D G B → {N : irs14Tm} → irs14Has D G N C →
      irs14FullCtx Δ Γ A D G (.prod B C)
  | pairRight {D G : List irs14Ty} {B C : irs14Ty} :
      {M : irs14Tm} → irs14Has D G M B → irs14FullCtx Δ Γ A D G C →
      irs14FullCtx Δ Γ A D G (.prod B C)
  | fst {D G : List irs14Ty} {B C : irs14Ty} :
      irs14FullCtx Δ Γ A D G (.prod B C) → irs14FullCtx Δ Γ A D G B
  | snd {D G : List irs14Ty} {B C : irs14Ty} :
      irs14FullCtx Δ Γ A D G (.prod B C) → irs14FullCtx Δ Γ A D G C
  | iteCond {D G : List irs14Ty} {B : irs14Ty} :
      irs14FullCtx Δ Γ A D G .bool → {N P : irs14Tm} → irs14Has D G N B →
      irs14Has D G P B → irs14FullCtx Δ Γ A D G B
  | iteTrue {D G : List irs14Ty} {B : irs14Ty} :
      {M P : irs14Tm} → irs14Has D G M .bool → irs14FullCtx Δ Γ A D G B →
      irs14Has D G P B → irs14FullCtx Δ Γ A D G B
  | iteFalse {D G : List irs14Ty} {B : irs14Ty} :
      {M N : irs14Tm} → irs14Has D G M .bool → irs14Has D G N B →
      irs14FullCtx Δ Γ A D G B → irs14FullCtx Δ Γ A D G B
  | letboxArg {D G : List irs14Ty} {B C : irs14Ty} :
      irs14FullCtx Δ Γ A D G (.box B) → {N : irs14Tm} → irs14Has (B :: D) G N C →
      irs14FullCtx Δ Γ A D G C
  | letboxBody {D G : List irs14Ty} {B C : irs14Ty} :
      {M : irs14Tm} → irs14Has D G M (.box B) → irs14FullCtx Δ Γ A (B :: D) G C →
      irs14FullCtx Δ Γ A D G C

/-- Plugging respects the contexts already tracked in the grammar. -/
noncomputable def irs14FullPlug {Δ Γ D G : List irs14Ty} {A B : irs14Ty}
    (K : irs14FullCtx Δ Γ A D G B) (M : irs14Tm) : irs14Tm := by
  induction K with
  | hole => exact M
  | @lam D G C B K ih => exact .lam C ih
  | @appLeft D G C B K N hN ih => exact .app ih N
  | @appRight D G C B N hN K ih => exact .app N ih
  | @pairLeft D G C B K N hN ih => exact .pair ih N
  | @pairRight D G C B N hN K ih => exact .pair N ih
  | fst K ih => exact .fst ih
  | snd K ih => exact .snd ih
  | @iteCond D G B K N P hN hP ih => exact .ite ih N P
  | @iteTrue D G B N P hN K hP ih => exact .ite N ih P
  | @iteFalse D G B N P hN hP K ih => exact .ite N P ih
  | @letboxArg D G C B K N hN ih => exact .letbox ih N
  | @letboxBody D G C B N hN K ih => exact .letbox N ih

/-- Every permitted context preserves the declared source typing. -/
theorem irs14FullPlug_typed {Δ Γ D G : List irs14Ty} {A B : irs14Ty}
    (K : irs14FullCtx Δ Γ A D G B) {M : irs14Tm} (hM : irs14Has Δ Γ M A) :
    irs14Has D G (irs14FullPlug K M) B := by
  induction K with
  | hole => exact hM
  | lam K ih => exact .lam ih
  | appLeft K hN ih => exact .app ih hN
  | appRight hN K ih => exact .app hN ih
  | pairLeft K hN ih => exact .pair ih hN
  | pairRight hN K ih => exact .pair hN ih
  | fst K ih => exact .fst ih
  | snd K ih => exact .snd ih
  | iteCond K hN hP ih => exact .ite ih hN hP
  | iteTrue hN K hP ih => exact .ite hN ih hP
  | iteFalse hN hP K ih => exact .ite hN hP ih
  | letboxArg K hN ih => exact .letbox ih hN
  | letboxBody hN K ih => exact .letbox hN ih

/-- Declared observable ground types. -/
inductive irs14FullGround : irs14Ty → Prop where
  | bool : irs14FullGround .bool
  | nat : irs14FullGround .nat

/-- Bool/Nat observations in exactly the displayed typed closing grammar. -/
def irs14FullObsEq (C : (Nat → Tree) → irs14Tm → Tree)
    (Δ Γ : List irs14Ty) (M N : irs14Tm) (A : irs14Ty) : Prop :=
  ∀ B, irs14FullGround B → ∀ K : irs14FullCtx Δ Γ A [] [] B, ∀ δ γ r,
    Eval (C δ (irs14FullPlug K M)) γ r ↔ Eval (C δ (irs14FullPlug K N)) γ r

theorem irs14FullObsEq_refl (C : (Nat → Tree) → irs14Tm → Tree)
    (Δ Γ : List irs14Ty) (M : irs14Tm) (A : irs14Ty) : irs14FullObsEq C Δ Γ M M A :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem irs14FullObsEq_symm {C : (Nat → Tree) → irs14Tm → Tree}
    {Δ Γ : List irs14Ty} {M N : irs14Tm} {A : irs14Ty} (h : irs14FullObsEq C Δ Γ M N A) :
    irs14FullObsEq C Δ Γ N M A := fun B hB K δ γ r => (h B hB K δ γ r).symm

/-- **Restricted observational equality is transitive.** -/
theorem irs14FullObsEq_trans {C : (Nat → Tree) → irs14Tm → Tree}
    {Δ Γ : List irs14Ty} {M N P : irs14Tm} {A : irs14Ty}
    (h : irs14FullObsEq C Δ Γ M N A) (h' : irs14FullObsEq C Δ Γ N P A) :
    irs14FullObsEq C Δ Γ M P A := fun B hB K δ γ r => (h B hB K δ γ r).trans (h' B hB K δ γ r)

inductive irs14FullEq : List irs14Ty → List irs14Ty → irs14Tm → irs14Tm → irs14Ty → Prop where
  | refl {Δ Γ M A} : irs14Has Δ Γ M A → irs14FullEq Δ Γ M M A
  | symm {Δ Γ M N A} : irs14FullEq Δ Γ M N A → irs14FullEq Δ Γ N M A
  | trans {Δ Γ M N P A} :
      irs14FullEq Δ Γ M N A → irs14FullEq Δ Γ N P A → irs14FullEq Δ Γ M P A
  | congr {Δ Γ D G M N A B} (K : irs14FullCtx Δ Γ A D G B) :
      irs14FullEq Δ Γ M N A → irs14FullEq D G (irs14FullPlug K M) (irs14FullPlug K N) B
  | beta {Δ Γ M N A B} : irs14Has Δ (A :: Γ) M B → irs14Has Δ Γ N A →
      irs14FullEq Δ Γ (.app (.lam A M) N) (M.osubst (irs14FullOInst N)) B
  | betaBox {Δ Γ M N A B} : irs14Has Δ [] M A → irs14Has (A :: Δ) Γ N B →
      irs14FullEq Δ Γ (.letbox (.box M) N) (N.msubst (irs14FullMInst M)) B
  | fix {Δ Γ M A} : irs14Has Δ [.box A] M A →
      irs14FullEq Δ Γ (.fix A M) (M.osubst (irs14FullOInst (.box (.fix A M)))) A
  | fst {Δ Γ M N A B} : irs14Has Δ Γ M A → irs14Has Δ Γ N B →
      irs14FullEq Δ Γ (.fst (.pair M N)) M A
  | snd {Δ Γ M N A B} : irs14Has Δ Γ M A → irs14Has Δ Γ N B →
      irs14FullEq Δ Γ (.snd (.pair M N)) N B
  | iteTrue {Δ Γ M N A} : irs14Has Δ Γ M A → irs14Has Δ Γ N A →
      irs14FullEq Δ Γ (.ite .tru M N) M A
  | iteFalse {Δ Γ M N A} : irs14Has Δ Γ M A → irs14Has Δ Γ N A →
      irs14FullEq Δ Γ (.ite .fls M N) N A

  | natSucc {Δ Γ} (q : Nat) :
      irs14FullEq Δ Γ (.app .succ (.numeral q)) (.numeral (q + 1)) .nat
  | natPred {Δ Γ} (q : Nat) :
      irs14FullEq Δ Γ (.app .pred (.numeral q)) (.numeral (q - 1)) .nat
  | natZeroTrue {Δ Γ} : irs14FullEq Δ Γ (.app .iszero (.numeral 0)) .tru .bool
  | natZeroFalse {Δ Γ} (q : Nat) :
      irs14FullEq Δ Γ (.app .iszero (.numeral (q + 1))) .fls .bool
  | eqCode {Δ Γ A M N} : irs14Has Δ [] M A → irs14Has Δ [] N A →
      irs14FullMBound 0 M → irs14FullMBound 0 N →
      irs14FullEq Δ Γ (.app (.app (.eqc A) (.box M)) (.box N))
        (if M = N then .tru else .fls) .bool

/-- Semantic composition preserves the exact typed context grammar. -/
noncomputable def irs14FullCtx_comp {Δ Γ D G E H : List irs14Ty} {A B C : irs14Ty}
    (K : irs14FullCtx D G B E H C) (L : irs14FullCtx Δ Γ A D G B) : irs14FullCtx Δ Γ A E H C := by
  induction K with
  | hole => exact L
  | lam K ih => exact .lam ih
  | appLeft K hN ih => exact .appLeft ih hN
  | appRight hN K ih => exact .appRight hN ih
  | pairLeft K hN ih => exact .pairLeft ih hN
  | pairRight hN K ih => exact .pairRight hN ih
  | fst K ih => exact .fst ih
  | snd K ih => exact .snd ih
  | iteCond K hN hP ih => exact .iteCond ih hN hP
  | iteTrue hN K hP ih => exact .iteTrue hN ih hP
  | iteFalse hN hP K ih => exact .iteFalse hN hP ih
  | letboxArg K hN ih => exact .letboxArg ih hN
  | letboxBody hN K ih => exact .letboxBody hN ih

/-- Plugging a composition is literal nested plugging. -/
theorem irs14FullPlug_comp {Δ Γ D G E H : List irs14Ty} {A B C : irs14Ty}
    (K : irs14FullCtx D G B E H C) (L : irs14FullCtx Δ Γ A D G B) (M : irs14Tm) :
    irs14FullPlug (irs14FullCtx_comp K L) M = irs14FullPlug K (irs14FullPlug L M) := by
  induction K <;> simp_all [irs14FullCtx_comp, irs14FullPlug]

/-- **Observation is compatible with every permitted typed context.** -/
theorem irs14FullObsEq_context {C : (Nat → Tree) → irs14Tm → Tree}
    {Δ Γ D G : List irs14Ty} {A B : irs14Ty} {M N : irs14Tm}
    (h : irs14FullObsEq C Δ Γ M N A) (L : irs14FullCtx Δ Γ A D G B) :
    irs14FullObsEq C D G (irs14FullPlug L M) (irs14FullPlug L N) B := by
  intro O hO K δ γ r
  simpa only [irs14FullPlug_comp] using h O hO (irs14FullCtx_comp K L) δ γ r


end TreeCalculus

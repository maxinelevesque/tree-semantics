/-
# Full ground syntax for the reified call-by-name branch

**`irs14Has`** specifies Bool, Nat, arrows, products and code, all PCF ground
constants, unrestricted intensional fix, and a single computable intensional
primitive: equality of reified closed source syntax. **`irs14Embed_typed`**
embeds every existing typing derivation without a fix-free restriction.
The embedding is syntactic and typing-preserving; it asserts no preservation
of the old compiled-tree `eqc` semantics.

Not proved here. No CBN equation-soundness or compiler adequacy theorem is
claimed by the syntax module, and no arbitrary noncomputable intensional
signature or categorical model is supplied.
-/
import TreeCalculus.IntRecSyntax

namespace TreeCalculus

/-- Full core ground types, with the existing product extension. -/
inductive irs14Ty where
  | bool | nat
  | arr : irs14Ty → irs14Ty → irs14Ty
  | prod : irs14Ty → irs14Ty → irs14Ty
  | box : irs14Ty → irs14Ty
  deriving DecidableEq, Repr

/-- Source syntax. The only intensional constant is reified-source equality. -/
inductive irs14Tm where
  | mv : Nat → irs14Tm
  | v : Nat → irs14Tm
  | lam : irs14Ty → irs14Tm → irs14Tm
  | app : irs14Tm → irs14Tm → irs14Tm
  | pair : irs14Tm → irs14Tm → irs14Tm
  | fst : irs14Tm → irs14Tm
  | snd : irs14Tm → irs14Tm
  | tru | fls
  | ite : irs14Tm → irs14Tm → irs14Tm → irs14Tm
  | box : irs14Tm → irs14Tm
  | letbox : irs14Tm → irs14Tm → irs14Tm
  | fix : irs14Ty → irs14Tm → irs14Tm
  | eqc : irs14Ty → irs14Tm
  | numeral : Nat → irs14Tm
  | succ | pred | iszero
  deriving DecidableEq, Repr

/-- Dual-context typing with Bool and Nat ground observations. -/
inductive irs14Has : List irs14Ty → List irs14Ty → irs14Tm → irs14Ty → Prop where
  | mv {Δ Γ i A} : Δ[i]? = some A → irs14Has Δ Γ (.mv i) A
  | v {Δ Γ i A} : Γ[i]? = some A → irs14Has Δ Γ (.v i) A
  | lam {Δ Γ A B M} : irs14Has Δ (A :: Γ) M B → irs14Has Δ Γ (.lam A M) (.arr A B)
  | app {Δ Γ A B M N} : irs14Has Δ Γ M (.arr A B) → irs14Has Δ Γ N A →
      irs14Has Δ Γ (.app M N) B
  | pair {Δ Γ A B M N} : irs14Has Δ Γ M A → irs14Has Δ Γ N B →
      irs14Has Δ Γ (.pair M N) (.prod A B)
  | fst {Δ Γ A B M} : irs14Has Δ Γ M (.prod A B) → irs14Has Δ Γ (.fst M) A
  | snd {Δ Γ A B M} : irs14Has Δ Γ M (.prod A B) → irs14Has Δ Γ (.snd M) B
  | tru {Δ Γ} : irs14Has Δ Γ .tru .bool
  | fls {Δ Γ} : irs14Has Δ Γ .fls .bool
  | ite {Δ Γ A M N P} : irs14Has Δ Γ M .bool → irs14Has Δ Γ N A → irs14Has Δ Γ P A →
      irs14Has Δ Γ (.ite M N P) A
  | box {Δ Γ A M} : irs14Has Δ [] M A → irs14Has Δ Γ (.box M) (.box A)
  | letbox {Δ Γ A B M N} : irs14Has Δ Γ M (.box A) → irs14Has (A :: Δ) Γ N B →
      irs14Has Δ Γ (.letbox M N) B
  | fix {Δ Γ A M} : irs14Has Δ [.box A] M A → irs14Has Δ Γ (.fix A M) A
  | eqc {Δ Γ A} : irs14Has Δ Γ (.eqc A) (.arr (.box A) (.arr (.box A) .bool))
  | numeral {Δ Γ} (n : Nat) : irs14Has Δ Γ (.numeral n) .nat
  | succ {Δ Γ} : irs14Has Δ Γ .succ (.arr .nat .nat)
  | pred {Δ Γ} : irs14Has Δ Γ .pred (.arr .nat .nat)
  | iszero {Δ Γ} : irs14Has Δ Γ .iszero (.arr .nat .bool)

/-- Type embedding from the old fragment. -/
def irs14EmbedTy : IrcTy → irs14Ty
  | .bool => .bool
  | .arr A B => .arr (irs14EmbedTy A) (irs14EmbedTy B)
  | .prod A B => .prod (irs14EmbedTy A) (irs14EmbedTy B)
  | .box A => .box (irs14EmbedTy A)

/-- Term embedding, retaining all annotations. -/
def irs14Embed : IrcTm → irs14Tm
  | .mv i => .mv i
  | .v i => .v i
  | .lam A M => .lam (irs14EmbedTy A) (irs14Embed M)
  | .app M N => .app (irs14Embed M) (irs14Embed N)
  | .pair M N => .pair (irs14Embed M) (irs14Embed N)
  | .fst M => .fst (irs14Embed M)
  | .snd M => .snd (irs14Embed M)
  | .tru => .tru
  | .fls => .fls
  | .ite M N P => .ite (irs14Embed M) (irs14Embed N) (irs14Embed P)
  | .box M => .box (irs14Embed M)
  | .letbox M N => .letbox (irs14Embed M) (irs14Embed N)
  | .fix A M => .fix (irs14EmbedTy A) (irs14Embed M)
  | .eqc A => .eqc (irs14EmbedTy A)

/-- Lookup commutes with type embedding. -/
theorem irs14Embed_lookup {Γ : List IrcTy} {i : Nat} {A : IrcTy}
    (hi : Γ[i]? = some A) : (Γ.map irs14EmbedTy)[i]? = some (irs14EmbedTy A) := by
  simpa only [List.getElem?_map, hi, Option.map_some] using
    (congrArg (Option.map irs14EmbedTy) hi)

/-- **The existing fragment embeds with all typing derivations preserved.** -/
theorem irs14Embed_typed {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy}
    (h : IrcHas Δ Γ M A) :
    irs14Has (Δ.map irs14EmbedTy) (Γ.map irs14EmbedTy) (irs14Embed M) (irs14EmbedTy A) := by
  induction h with
  | mv hi => exact .mv (irs14Embed_lookup hi)
  | v hi => exact .v (irs14Embed_lookup hi)
  | lam _ ih => exact .lam ih
  | app _ _ ih ih' => exact .app ih ih'
  | pair _ _ ih ih' => exact .pair ih ih'
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | tru => exact .tru
  | fls => exact .fls
  | ite _ _ _ ih ih' ih'' => exact .ite ih ih' ih''
  | box _ ih => exact .box ih
  | letbox _ _ ih ih' => exact .letbox ih ih'
  | fix _ ih => exact .fix ih
  | eqc => exact .eqc

end TreeCalculus

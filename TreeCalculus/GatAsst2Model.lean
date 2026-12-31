/-
# The assistant completed, I: a normalizing model of the whole type theory

Round 7's normalizer (`GatAsstNbE`) is complete for the βη-theory of the
simply typed fragment, but completeness for `TT.pres` itself needs
*conservativity*: an equation between translated fragment terms that
`TT.pres` derives (possibly through dependent types, the universe and terms
that are not translations) must already hold between normal forms. The
standard route is a model of all of `TT.pres` in which the translations of
fragment terms denote their normal forms. This module builds such a model,
`gjaModel`, a model in sets in the style of `tsModel` (`GatTTSem`), and checks
all 73 declarations (`gjaModel_isModel`). `GatAsst2Frag` and `GatAsst2Rel`
then compute what fragment terms denote, and `GatAsst2Conserv` draws the
conclusion.

**Why the set model does not do.** `tsModel` interprets `Bool` by Lean's
booleans, so it validates `if x then true else false = x` and every law of a
finite type, which `TT.pres` does not derive. Here a boolean is `true`,
`false`, or a *neutral* one (`GjaB.ne`): a family, indexed by a de Bruijn
level `k` (the number of variables in scope), of raw terms `GjaR`
(Berger–Schwichtenberg's term families). Dependent elimination of a neutral
boolean, at any motive, needs an element of the motive at that neutral, so
every type of the model carries a *reflection* of raw neutral families into
its elements and a *reification* of its elements back to raw terms, with a
raw name for its type (`GjaSTy`: a carrier with `refl`, `reify`, `name`), and
`if b ct cf` at a neutral `b` reflects the raw `if` of `b` and the reified
branches into the motive at `b` (`gjaIf`). Π reflects by applying the
neutral to the reified argument and reifies a function by applying it to a
fresh variable, level `k`, under a `λ` annotated with the domain's name
(`gjaPi`); Σ by projections and pairs (`gjaSg`). This is normalization by
evaluation, read as a model.

**The universe, without size problems.** A code of `U` is itself a *small*
type of the model (a `GjaSTy` in `Type`), so `U` is the large type whose
carrier is the type of small types (`gjaUStr`), and `El a` is the small type
`a` denotes: `El (π a b) = Π (El a) (El b)` and `El bool = Bool` hold
literally, without the finite universe of `GatTTSemCode`. Types are therefore
small (`tyS`, a family of `GjaSTy.{0}`) or large (`tyL`, a family of
`GjaSTy.{1}`); Π and Σ are universe polymorphic (`gjaPi.{u,v}`), and the
operations dispatch on the size of their arguments (`gjaTyCase`). Contexts
are types in `Type 1` (environments), terms are sections, substitutions are
functions, as in `tsModel`. The neutral case of `if` at a non-fragment motive
gives some element (whatever reflection produces): soundness only needs the
axioms to hold, and every axiom of `TT.pres` that mentions `if` is a β-law at
`true` or `false` or a substitution law, which holds pointwise. At the
universe, a neutral code is a one-element type named by the neutral
(`gjaNeuSTy`); this is a choice, made so that the model tells such a code
apart from `bool` (`GatAsst2Univ`).

* `GjaR`                          raw terms with de Bruijn levels and raw type names
* **`GjaSTy`**, `gjaPi`, `gjaSg`, `GjaB`, `gjaBoolSTy`, `gjaNeuSTy`, `gjaUStr`, **`gjaIf`**
                                  types with reflection and reification
* `GjaV`, `gjaCon`, `gjaTyS`, `gjaTyL`, `gjaTyCase`, `gjaSub`, `gjaTmS`, `gjaTmL`
                                  values and lookups
* `gjaOpId` … `gjaOpBoolC`, `gjaOp`, `gjaMem`, **`gjaModel`**
* **`gjaModel_isModel`**          **`gjaModel` is a model of all 73 declarations of `TT.pres`**
* `gjaModel_sound`                so every derivable judgement holds in it

Not proved here. Anything about what the model does on the fragment
(`GatAsst2Frag`, `GatAsst2Rel`). Reflection and reification are not shown to
behave well on types outside the simply typed fragment (dependent families,
the universe): there the model only has to satisfy the axioms, and does, and
its neutral elements carry little information (a neutral code is a
one-element type with a name). The model is not a normalization proof for
`TT.pres`: normal forms of dependent terms are not read back or compared.
-/
import TreeCalculus.GatTT
import TreeCalculus.GatModel

namespace TreeCalculus
namespace Gat

universe u v

/-! ## Raw terms, and types with reflection and reification -/

/-- **Raw terms**: variables are de Bruijn *levels*; `λ` carries a raw name of
its domain type; `tyB`, `tyPi`, `tySg` are raw type names. -/
inductive GjaR : Type where
  | var (l : Nat)
  | app (f a : GjaR)
  | fst (p : GjaR)
  | snd (p : GjaR)
  | ite (b x y : GjaR)
  | lam (a t : GjaR)
  | pair (x y : GjaR)
  | tt
  | ff
  | tyB
  | tyPi (a b : GjaR)
  | tySg (a b : GjaR)
  | junk
  deriving DecidableEq, Repr

/-- **A type of the model**: a carrier, a reflection of raw neutral families
(indexed by the level of the next free variable) into it, a reification of
its elements to raw families, and a raw name. -/
structure GjaSTy : Type (u + 1) where
  T : Type u
  refl : (Nat → GjaR) → T
  reify : T → Nat → GjaR
  name : GjaR

/-- **Dependent products**: Lean's dependent functions; a neutral is reflected
by applying it to the reified argument, a function is reified at level `k` by
applying it to the reflected variable `k`. -/
@[reducible] def gjaPi (A : GjaSTy.{u}) (B : A.T → GjaSTy.{v}) : GjaSTy.{max u v} where
  T := (x : A.T) → (B x).T
  refl r := fun x => (B x).refl (fun k => .app (r k) (A.reify x k))
  reify f := fun k =>
    .lam A.name ((B (A.refl fun _ => .var k)).reify (f (A.refl fun _ => .var k)) (k + 1))
  name := .tyPi A.name (B (A.refl fun _ => .junk)).name

/-- **Dependent sums**: dependent pairs; a neutral is reflected by its
projections. -/
@[reducible] def gjaSg (A : GjaSTy.{u}) (B : A.T → GjaSTy.{v}) : GjaSTy.{max u v} where
  T := (x : A.T) × (B x).T
  refl r := ⟨A.refl (fun k => .fst (r k)), (B (A.refl fun k => .fst (r k))).refl (fun k => .snd (r k))⟩
  reify p := fun k => .pair (A.reify p.1 k) ((B p.1).reify p.2 k)
  name := .tySg A.name (B (A.refl fun _ => .junk)).name

/-- **Booleans of the model**: `true`, `false`, or a neutral family of raw terms. -/
inductive GjaB : Type where
  | tt
  | ff
  | ne (r : Nat → GjaR)

instance : Inhabited GjaB := ⟨.tt⟩

def gjaBReify : GjaB → Nat → GjaR
  | .tt => fun _ => .tt
  | .ff => fun _ => .ff
  | .ne r => r

/-- The booleans as a type of the model. -/
@[reducible] def gjaBoolSTy : GjaSTy.{0} := ⟨GjaB, GjaB.ne, gjaBReify, .tyB⟩

/-- The small type a neutral code denotes: a one-element type, named by the
neutral (at level 0), so that it differs from every code with another name. -/
@[reducible] def gjaNeuSTy (r : Nat → GjaR) : GjaSTy.{0} :=
  ⟨PUnit, fun _ => PUnit.unit, fun _ _ => .junk, r 0⟩

/-- **The universe**: its carrier is the type of small types; a neutral code is
a one-element type named by the neutral (`gjaNeuSTy`); a code is read back as
its raw name. -/
@[reducible] def gjaUStr : GjaSTy.{1} := ⟨GjaSTy.{0}, gjaNeuSTy, fun c _ => c.name, .junk⟩

/-- **Dependent elimination of the booleans**: the β-laws at `true` and `false`;
at a neutral, the reflection of the raw `if` in the motive at that neutral. -/
def gjaIf {C : GjaB → GjaSTy.{u}} (x : (C .tt).T) (y : (C .ff).T) : (b : GjaB) → (C b).T
  | .tt => x
  | .ff => y
  | .ne r => (C (.ne r)).refl (fun k => .ite (r k) ((C .tt).reify x k) ((C .ff).reify y k))

/-! ## Values -/

/-- **The values of the model**: contexts (types of environments), small and
large types over a context (families), terms of each, substitutions, and
`junk`. -/
inductive GjaV : Type 2 where
  | junk
  | con (Γ : Type 1)
  | tyS (Γ : Type 1) (A : Γ → GjaSTy.{0})
  | tyL (Γ : Type 1) (A : Γ → GjaSTy.{1})
  | tmS (Γ : Type 1) (A : Γ → GjaSTy.{0}) (t : (γ : Γ) → (A γ).T)
  | tmL (Γ : Type 1) (A : Γ → GjaSTy.{1}) (t : (γ : Γ) → (A γ).T)
  | sub (Γ Δ : Type 1) (f : Γ → Δ)

instance : Inhabited GjaV := ⟨.junk⟩

/-! ## Lookups -/

def gjaCon : GjaV → Option (Type 1)
  | .con Γ => some Γ
  | _ => none

noncomputable def gjaTyS (Γ : Type 1) (v : GjaV) : Option (Γ → GjaSTy.{0}) :=
  open Classical in if h : ∃ A, v = .tyS Γ A then some h.choose else none

noncomputable def gjaTyL (Γ : Type 1) (v : GjaV) : Option (Γ → GjaSTy.{1}) :=
  open Classical in if h : ∃ A, v = .tyL Γ A then some h.choose else none

noncomputable def gjaSub (Γ Δ : Type 1) (v : GjaV) : Option (Γ → Δ) :=
  open Classical in if h : ∃ f, v = .sub Γ Δ f then some h.choose else none

noncomputable def gjaTmS (Γ : Type 1) (A : Γ → GjaSTy.{0}) (v : GjaV) : Option ((γ : Γ) → (A γ).T) :=
  open Classical in if h : ∃ t, v = .tmS Γ A t then some h.choose else none

noncomputable def gjaTmL (Γ : Type 1) (A : Γ → GjaSTy.{1}) (v : GjaV) : Option ((γ : Γ) → (A γ).T) :=
  open Classical in if h : ∃ t, v = .tmL Γ A t then some h.choose else none

/-- Dispatch on the size of a type value over `Γ`. -/
noncomputable def gjaTyCase (Γ : Type 1) (a : GjaV) (fS : (Γ → GjaSTy.{0}) → Option GjaV)
    (fL : (Γ → GjaSTy.{1}) → Option GjaV) : Option GjaV :=
  match gjaTyS Γ a with
  | some A => fS A
  | none => match gjaTyL Γ a with
    | some A => fL A
    | none => none

theorem gjaCon_con (Γ : Type 1) : gjaCon (.con Γ) = some Γ := rfl

theorem gjaTyS_tyS (Γ : Type 1) (A : Γ → GjaSTy.{0}) : gjaTyS Γ (.tyS Γ A) = some A := by
  unfold gjaTyS
  split
  · rename_i h
    exact congrArg some (eq_of_heq (GjaV.tyS.inj h.choose_spec).2).symm
  · rename_i h
    exact (h ⟨A, rfl⟩).elim

theorem gjaTyL_tyL (Γ : Type 1) (A : Γ → GjaSTy.{1}) : gjaTyL Γ (.tyL Γ A) = some A := by
  unfold gjaTyL
  split
  · rename_i h
    exact congrArg some (eq_of_heq (GjaV.tyL.inj h.choose_spec).2).symm
  · rename_i h
    exact (h ⟨A, rfl⟩).elim

theorem gjaTyS_tyL (Γ Γ' : Type 1) (A : Γ' → GjaSTy.{1}) : gjaTyS Γ (.tyL Γ' A) = none := by
  unfold gjaTyS
  split
  · rename_i h
    obtain ⟨_, h⟩ := h
    cases h
  · rfl

theorem gjaSub_sub (Γ Δ : Type 1) (f : Γ → Δ) : gjaSub Γ Δ (.sub Γ Δ f) = some f := by
  unfold gjaSub
  split
  · rename_i h
    exact congrArg some (eq_of_heq (GjaV.sub.inj h.choose_spec).2.2).symm
  · rename_i h
    exact (h ⟨f, rfl⟩).elim

theorem gjaTmS_tm (Γ : Type 1) (A : Γ → GjaSTy.{0}) (t : (γ : Γ) → (A γ).T) :
    gjaTmS Γ A (.tmS Γ A t) = some t := by
  unfold gjaTmS
  split
  · rename_i h
    exact congrArg some (eq_of_heq (GjaV.tmS.inj h.choose_spec).2.2).symm
  · rename_i h
    exact (h ⟨t, rfl⟩).elim

theorem gjaTmL_tm (Γ : Type 1) (A : Γ → GjaSTy.{1}) (t : (γ : Γ) → (A γ).T) :
    gjaTmL Γ A (.tmL Γ A t) = some t := by
  unfold gjaTmL
  split
  · rename_i h
    exact congrArg some (eq_of_heq (GjaV.tmL.inj h.choose_spec).2.2).symm
  · rename_i h
    exact (h ⟨t, rfl⟩).elim

theorem gjaTyCase_S (Γ : Type 1) (A : Γ → GjaSTy.{0}) (fS : (Γ → GjaSTy.{0}) → Option GjaV)
    (fL : (Γ → GjaSTy.{1}) → Option GjaV) : gjaTyCase Γ (.tyS Γ A) fS fL = fS A := by
  unfold gjaTyCase
  rw [gjaTyS_tyS]

theorem gjaTyCase_L (Γ : Type 1) (A : Γ → GjaSTy.{1}) (fS : (Γ → GjaSTy.{0}) → Option GjaV)
    (fL : (Γ → GjaSTy.{1}) → Option GjaV) : gjaTyCase Γ (.tyL Γ A) fS fL = fL A := by
  unfold gjaTyCase
  rw [gjaTyS_tyL, gjaTyL_tyL]

theorem gjaBind_some.{w, w'} {α : Type w} {β : Type w'} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

theorem gjaGetD_some.{w} {α : Type w} (a d : α) : (some a).getD d = a := rfl

/-! ## The operations -/

/-- 4: id -/
noncomputable def gjaOpId : List GjaV → GjaV
  | [g] => ((gjaCon g).bind fun Γ => some (GjaV.sub Γ Γ fun γ => γ)).getD .junk
  | _ => .junk

/-- 5: u ∘ s -/
noncomputable def gjaOpComp : List GjaV → GjaV
  | [g, d, t, s, u] => ((gjaCon g).bind fun Γ => (gjaCon d).bind fun Δ => (gjaCon t).bind fun Θ =>
    (gjaSub Γ Δ s).bind fun f => (gjaSub Δ Θ u).bind fun h =>
    some (GjaV.sub Γ Θ fun γ => h (f γ))).getD .junk
  | _ => .junk

/-- 9: A[σ] -/
noncomputable def gjaOpTySub : List GjaV → GjaV
  | [g, d, a, s] => ((gjaCon g).bind fun Γ => (gjaCon d).bind fun Δ => (gjaSub Γ Δ s).bind fun f =>
    gjaTyCase Δ a (fun A => some (GjaV.tyS Γ fun γ => A (f γ)))
      (fun A => some (GjaV.tyL Γ fun γ => A (f γ)))).getD .junk
  | _ => .junk

/-- 12: t[σ] -/
noncomputable def gjaOpTmSub : List GjaV → GjaV
  | [g, d, a, t, s] => ((gjaCon g).bind fun Γ => (gjaCon d).bind fun Δ => (gjaSub Γ Δ s).bind fun f =>
    gjaTyCase Δ a
      (fun A => (gjaTmS Δ A t).bind fun w => some (GjaV.tmS Γ (fun γ => A (f γ)) fun γ => w (f γ)))
      (fun A => (gjaTmL Δ A t).bind fun w => some (GjaV.tmL Γ (fun γ => A (f γ)) fun γ => w (f γ)))).getD .junk
  | _ => .junk

/-- 14: Γ.A -/
noncomputable def gjaOpExt : List GjaV → GjaV
  | [g, a] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a (fun A => some (GjaV.con (Sigma fun γ => (A γ).T)))
      (fun A => some (GjaV.con (Sigma fun γ => (A γ).T)))).getD .junk
  | _ => .junk

/-- 15: p -/
noncomputable def gjaOpP : List GjaV → GjaV
  | [g, a] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a (fun A => some (GjaV.sub (Sigma fun γ => (A γ).T) Γ fun x => x.1))
      (fun A => some (GjaV.sub (Sigma fun γ => (A γ).T) Γ fun x => x.1))).getD .junk
  | _ => .junk

/-- 16: q -/
noncomputable def gjaOpQ : List GjaV → GjaV
  | [g, a] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a (fun A => some (GjaV.tmS (Sigma fun γ => (A γ).T) (fun x => A x.1) fun x => x.2))
      (fun A => some (GjaV.tmL (Sigma fun γ => (A γ).T) (fun x => A x.1) fun x => x.2))).getD .junk
  | _ => .junk

/-- 17: ⟨σ, t⟩ -/
noncomputable def gjaOpPair : List GjaV → GjaV
  | [g, d, a, s, t] => ((gjaCon g).bind fun Γ => (gjaCon d).bind fun Δ => (gjaSub Γ Δ s).bind fun f =>
    gjaTyCase Δ a
      (fun A => (gjaTmS Γ (fun γ => A (f γ)) t).bind fun w =>
        some (GjaV.sub Γ (Sigma fun δ => (A δ).T) fun γ => ⟨f γ, w γ⟩))
      (fun A => (gjaTmL Γ (fun γ => A (f γ)) t).bind fun w =>
        some (GjaV.sub Γ (Sigma fun δ => (A δ).T) fun γ => ⟨f γ, w γ⟩))).getD .junk
  | _ => .junk

/-- 21: ◇ -/
noncomputable def gjaOpEmp : List GjaV → GjaV
  | [] => GjaV.con PUnit
  | _ => .junk

/-- 22: ε -/
noncomputable def gjaOpEps : List GjaV → GjaV
  | [g] => ((gjaCon g).bind fun Γ => some (GjaV.sub Γ PUnit fun _ => PUnit.unit)).getD .junk
  | _ => .junk

/-- 26: Π A B -/
noncomputable def gjaOpPi : List GjaV → GjaV
  | [g, a, b] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => some (GjaV.tyS Γ fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩))
        (fun B => some (GjaV.tyL Γ fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩)))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => some (GjaV.tyL Γ fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩))
        (fun B => some (GjaV.tyL Γ fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩)))).getD .junk
  | _ => .junk

/-- 27: λ t -/
noncomputable def gjaOpLam : List GjaV → GjaV
  | [g, a, b, t] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmS (Sigma fun γ => (A γ).T) B t).bind fun w =>
          some (GjaV.tmS Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) fun γ x => w ⟨γ, x⟩))
        (fun B => (gjaTmL (Sigma fun γ => (A γ).T) B t).bind fun w =>
          some (GjaV.tmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) fun γ x => w ⟨γ, x⟩)))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmS (Sigma fun γ => (A γ).T) B t).bind fun w =>
          some (GjaV.tmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) fun γ x => w ⟨γ, x⟩))
        (fun B => (gjaTmL (Sigma fun γ => (A γ).T) B t).bind fun w =>
          some (GjaV.tmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) fun γ x => w ⟨γ, x⟩)))).getD .junk
  | _ => .junk

/-- 28: app t -/
noncomputable def gjaOpApp : List GjaV → GjaV
  | [g, a, b, t] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmS Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmS (Sigma fun γ => (A γ).T) B fun p => w p.1 p.2))
        (fun B => (gjaTmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmL (Sigma fun γ => (A γ).T) B fun p => w p.1 p.2)))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmS (Sigma fun γ => (A γ).T) B fun p => w p.1 p.2))
        (fun B => (gjaTmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmL (Sigma fun γ => (A γ).T) B fun p => w p.1 p.2)))).getD .junk
  | _ => .junk

/-- 31: σ↑ -/
noncomputable def gjaOpLift : List GjaV → GjaV
  | [g, d, a, s] => ((gjaCon g).bind fun Γ => (gjaCon d).bind fun Δ => (gjaSub Γ Δ s).bind fun f =>
    gjaTyCase Δ a
      (fun A => some (GjaV.sub (Sigma fun γ => (A (f γ)).T) (Sigma fun δ => (A δ).T)
        fun x => ⟨f x.1, x.2⟩))
      (fun A => some (GjaV.sub (Sigma fun γ => (A (f γ)).T) (Sigma fun δ => (A δ).T)
        fun x => ⟨f x.1, x.2⟩))).getD .junk
  | _ => .junk

/-- 35: ⟨u⟩ -/
noncomputable def gjaOpSg : List GjaV → GjaV
  | [g, a, u] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => (gjaTmS Γ A u).bind fun x =>
        some (GjaV.sub Γ (Sigma fun γ => (A γ).T) fun γ => ⟨γ, x γ⟩))
      (fun A => (gjaTmL Γ A u).bind fun x =>
        some (GjaV.sub Γ (Sigma fun γ => (A γ).T) fun γ => ⟨γ, x γ⟩))).getD .junk
  | _ => .junk

/-- 37: t · u -/
noncomputable def gjaOpApl : List GjaV → GjaV
  | [g, a, b, t, u] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmS Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          (gjaTmS Γ A u).bind fun x =>
          some (GjaV.tmS Γ (fun γ => B ⟨γ, x γ⟩) fun γ => w γ (x γ)))
        (fun B => (gjaTmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          (gjaTmS Γ A u).bind fun x =>
          some (GjaV.tmL Γ (fun γ => B ⟨γ, x γ⟩) fun γ => w γ (x γ))))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          (gjaTmL Γ A u).bind fun x =>
          some (GjaV.tmS Γ (fun γ => B ⟨γ, x γ⟩) fun γ => w γ (x γ)))
        (fun B => (gjaTmL Γ (fun γ => gjaPi (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          (gjaTmL Γ A u).bind fun x =>
          some (GjaV.tmL Γ (fun γ => B ⟨γ, x γ⟩) fun γ => w γ (x γ))))).getD .junk
  | _ => .junk

/-- 39: Σ A B -/
noncomputable def gjaOpSgTy : List GjaV → GjaV
  | [g, a, b] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => some (GjaV.tyS Γ fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩))
        (fun B => some (GjaV.tyL Γ fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩)))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => some (GjaV.tyL Γ fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩))
        (fun B => some (GjaV.tyL Γ fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩)))).getD .junk
  | _ => .junk

/-- 40: (x, y) -/
noncomputable def gjaOpPr : List GjaV → GjaV
  | [g, a, b, x, y] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmS Γ A x).bind fun w => (gjaTmS Γ (fun γ => B ⟨γ, w γ⟩) y).bind fun z =>
          some (GjaV.tmS Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) fun γ => ⟨w γ, z γ⟩))
        (fun B => (gjaTmS Γ A x).bind fun w => (gjaTmL Γ (fun γ => B ⟨γ, w γ⟩) y).bind fun z =>
          some (GjaV.tmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) fun γ => ⟨w γ, z γ⟩)))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmL Γ A x).bind fun w => (gjaTmS Γ (fun γ => B ⟨γ, w γ⟩) y).bind fun z =>
          some (GjaV.tmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) fun γ => ⟨w γ, z γ⟩))
        (fun B => (gjaTmL Γ A x).bind fun w => (gjaTmL Γ (fun γ => B ⟨γ, w γ⟩) y).bind fun z =>
          some (GjaV.tmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) fun γ => ⟨w γ, z γ⟩)))).getD .junk
  | _ => .junk

/-- 41: fst -/
noncomputable def gjaOpFst : List GjaV → GjaV
  | [g, a, b, t] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmS Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmS Γ A fun γ => (w γ).1))
        (fun B => (gjaTmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmS Γ A fun γ => (w γ).1)))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmL Γ A fun γ => (w γ).1))
        (fun B => (gjaTmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmL Γ A fun γ => (w γ).1)))).getD .junk
  | _ => .junk

/-- 42: snd -/
noncomputable def gjaOpSnd : List GjaV → GjaV
  | [g, a, b, t] => ((gjaCon g).bind fun Γ =>
    gjaTyCase Γ a
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmS Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmS Γ (fun γ => B ⟨γ, (w γ).1⟩) fun γ => (w γ).2))
        (fun B => (gjaTmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmL Γ (fun γ => B ⟨γ, (w γ).1⟩) fun γ => (w γ).2)))
      (fun A => gjaTyCase (Sigma fun γ => (A γ).T) b
        (fun B => (gjaTmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmS Γ (fun γ => B ⟨γ, (w γ).1⟩) fun γ => (w γ).2))
        (fun B => (gjaTmL Γ (fun γ => gjaSg (A γ) fun x => B ⟨γ, x⟩) t).bind fun w =>
          some (GjaV.tmL Γ (fun γ => B ⟨γ, (w γ).1⟩) fun γ => (w γ).2)))).getD .junk
  | _ => .junk

/-- 48: Bool -/
noncomputable def gjaOpBool : List GjaV → GjaV
  | [g] => ((gjaCon g).bind fun Γ => some (GjaV.tyS Γ fun _ => gjaBoolSTy)).getD .junk
  | _ => .junk

/-- 50: true -/
noncomputable def gjaOpTrue : List GjaV → GjaV
  | [g] => ((gjaCon g).bind fun Γ =>
    some (GjaV.tmS Γ (fun _ => gjaBoolSTy) fun _ => GjaB.tt)).getD .junk
  | _ => .junk

/-- 51: false -/
noncomputable def gjaOpFalse : List GjaV → GjaV
  | [g] => ((gjaCon g).bind fun Γ =>
    some (GjaV.tmS Γ (fun _ => gjaBoolSTy) fun _ => GjaB.ff)).getD .junk
  | _ => .junk

/-- 54: if C ct cf b -/
noncomputable def gjaOpIf : List GjaV → GjaV
  | [g, c, ct, cf, b] => ((gjaCon g).bind fun Γ =>
    gjaTyCase (Sigma fun _ : Γ => gjaBoolSTy.T) c
      (fun C => (gjaTmS Γ (fun γ => C ⟨γ, GjaB.tt⟩) ct).bind fun w =>
        (gjaTmS Γ (fun γ => C ⟨γ, GjaB.ff⟩) cf).bind fun z =>
        (gjaTmS Γ (fun _ => gjaBoolSTy) b).bind fun e =>
        some (GjaV.tmS Γ (fun γ => C ⟨γ, e γ⟩) fun γ =>
          gjaIf (C := fun x => C ⟨γ, x⟩) (w γ) (z γ) (e γ)))
      (fun C => (gjaTmL Γ (fun γ => C ⟨γ, GjaB.tt⟩) ct).bind fun w =>
        (gjaTmL Γ (fun γ => C ⟨γ, GjaB.ff⟩) cf).bind fun z =>
        (gjaTmS Γ (fun _ => gjaBoolSTy) b).bind fun e =>
        some (GjaV.tmL Γ (fun γ => C ⟨γ, e γ⟩) fun γ =>
          gjaIf (C := fun x => C ⟨γ, x⟩) (w γ) (z γ) (e γ)))).getD .junk
  | _ => .junk

/-- 58: U -/
noncomputable def gjaOpU : List GjaV → GjaV
  | [g] => ((gjaCon g).bind fun Γ => some (GjaV.tyL Γ fun _ => gjaUStr)).getD .junk
  | _ => .junk

/-- 60: El a -/
noncomputable def gjaOpEl : List GjaV → GjaV
  | [g, a] => ((gjaCon g).bind fun Γ => (gjaTmL Γ (fun _ => gjaUStr) a).bind fun c =>
    some (GjaV.tyS Γ fun γ => c γ)).getD .junk
  | _ => .junk

/-- 62: π a b -/
noncomputable def gjaOpPiC : List GjaV → GjaV
  | [g, a, b] => ((gjaCon g).bind fun Γ => (gjaTmL Γ (fun _ => gjaUStr) a).bind fun c =>
    (gjaTmL (Sigma fun γ => GjaSTy.T (c γ)) (fun _ => gjaUStr) b).bind fun e =>
    some (GjaV.tmL Γ (fun _ => gjaUStr) fun γ => gjaPi (c γ) fun x => e ⟨γ, x⟩)).getD .junk
  | _ => .junk

/-- 65: σ a b -/
noncomputable def gjaOpSgC : List GjaV → GjaV
  | [g, a, b] => ((gjaCon g).bind fun Γ => (gjaTmL Γ (fun _ => gjaUStr) a).bind fun c =>
    (gjaTmL (Sigma fun γ => GjaSTy.T (c γ)) (fun _ => gjaUStr) b).bind fun e =>
    some (GjaV.tmL Γ (fun _ => gjaUStr) fun γ => gjaSg (c γ) fun x => e ⟨γ, x⟩)).getD .junk
  | _ => .junk

/-- 68: bool -/
noncomputable def gjaOpBoolC : List GjaV → GjaV
  | [g] => ((gjaCon g).bind fun Γ =>
    some (GjaV.tmL Γ (fun _ => gjaUStr) fun _ => gjaBoolSTy)).getD .junk
  | _ => .junk

/-- The operation that is not one. -/
def gjaOpZ : List GjaV → GjaV := fun _ => .junk

/-- The operations, by position. -/
noncomputable def gjaOpTable : List (List GjaV → GjaV) :=
  [gjaOpZ, gjaOpZ, gjaOpZ, gjaOpZ, gjaOpId, gjaOpComp, gjaOpZ, gjaOpZ,
   gjaOpZ, gjaOpTySub, gjaOpZ, gjaOpZ, gjaOpTmSub, gjaOpZ, gjaOpExt, gjaOpP,
   gjaOpQ, gjaOpPair, gjaOpZ, gjaOpZ, gjaOpZ, gjaOpEmp, gjaOpEps, gjaOpZ,
   gjaOpZ, gjaOpZ, gjaOpPi, gjaOpLam, gjaOpApp, gjaOpZ, gjaOpZ, gjaOpLift,
   gjaOpZ, gjaOpZ, gjaOpZ, gjaOpSg, gjaOpZ, gjaOpApl, gjaOpZ, gjaOpSgTy,
   gjaOpPr, gjaOpFst, gjaOpSnd, gjaOpZ, gjaOpZ, gjaOpZ, gjaOpZ, gjaOpZ,
   gjaOpBool, gjaOpZ, gjaOpTrue, gjaOpFalse, gjaOpZ, gjaOpZ, gjaOpIf, gjaOpZ,
   gjaOpZ, gjaOpZ, gjaOpU, gjaOpZ, gjaOpEl, gjaOpZ, gjaOpPiC, gjaOpZ,
   gjaOpZ, gjaOpSgC, gjaOpZ, gjaOpZ, gjaOpBoolC]

/-- **The operations of the model**, at the positions of `TT.pres`. -/
noncomputable def gjaOp (k : Nat) (as : List GjaV) : GjaV := (gjaOpTable.getD k gjaOpZ) as

theorem gjaOp_4 (as : List GjaV) : gjaOp 4 as = gjaOpId as := rfl
theorem gjaOp_5 (as : List GjaV) : gjaOp 5 as = gjaOpComp as := rfl
theorem gjaOp_9 (as : List GjaV) : gjaOp 9 as = gjaOpTySub as := rfl
theorem gjaOp_12 (as : List GjaV) : gjaOp 12 as = gjaOpTmSub as := rfl
theorem gjaOp_14 (as : List GjaV) : gjaOp 14 as = gjaOpExt as := rfl
theorem gjaOp_15 (as : List GjaV) : gjaOp 15 as = gjaOpP as := rfl
theorem gjaOp_16 (as : List GjaV) : gjaOp 16 as = gjaOpQ as := rfl
theorem gjaOp_17 (as : List GjaV) : gjaOp 17 as = gjaOpPair as := rfl
theorem gjaOp_21 (as : List GjaV) : gjaOp 21 as = gjaOpEmp as := rfl
theorem gjaOp_22 (as : List GjaV) : gjaOp 22 as = gjaOpEps as := rfl
theorem gjaOp_26 (as : List GjaV) : gjaOp 26 as = gjaOpPi as := rfl
theorem gjaOp_27 (as : List GjaV) : gjaOp 27 as = gjaOpLam as := rfl
theorem gjaOp_28 (as : List GjaV) : gjaOp 28 as = gjaOpApp as := rfl
theorem gjaOp_31 (as : List GjaV) : gjaOp 31 as = gjaOpLift as := rfl
theorem gjaOp_35 (as : List GjaV) : gjaOp 35 as = gjaOpSg as := rfl
theorem gjaOp_37 (as : List GjaV) : gjaOp 37 as = gjaOpApl as := rfl
theorem gjaOp_39 (as : List GjaV) : gjaOp 39 as = gjaOpSgTy as := rfl
theorem gjaOp_40 (as : List GjaV) : gjaOp 40 as = gjaOpPr as := rfl
theorem gjaOp_41 (as : List GjaV) : gjaOp 41 as = gjaOpFst as := rfl
theorem gjaOp_42 (as : List GjaV) : gjaOp 42 as = gjaOpSnd as := rfl
theorem gjaOp_48 (as : List GjaV) : gjaOp 48 as = gjaOpBool as := rfl
theorem gjaOp_50 (as : List GjaV) : gjaOp 50 as = gjaOpTrue as := rfl
theorem gjaOp_51 (as : List GjaV) : gjaOp 51 as = gjaOpFalse as := rfl
theorem gjaOp_54 (as : List GjaV) : gjaOp 54 as = gjaOpIf as := rfl
theorem gjaOp_58 (as : List GjaV) : gjaOp 58 as = gjaOpU as := rfl
theorem gjaOp_60 (as : List GjaV) : gjaOp 60 as = gjaOpEl as := rfl
theorem gjaOp_62 (as : List GjaV) : gjaOp 62 as = gjaOpPiC as := rfl
theorem gjaOp_65 (as : List GjaV) : gjaOp 65 as = gjaOpSgC as := rfl
theorem gjaOp_68 (as : List GjaV) : gjaOp 68 as = gjaOpBoolC as := rfl

/-! ## The sorts -/

/-- `Con`. -/
def gjaMemCon : List GjaV → GjaV → Prop
  | [], x => ∃ Γ, x = .con Γ
  | _, _ => False

/-- `Sub Γ Δ`. -/
def gjaMemSub : List GjaV → GjaV → Prop
  | [g, d], x => ∃ Γ, g = .con Γ ∧ ∃ Δ, d = .con Δ ∧ ∃ f, x = .sub Γ Δ f
  | _, _ => False

/-- `Ty Γ`: the small and the large families. -/
def gjaMemTy : List GjaV → GjaV → Prop
  | [g], x => ∃ Γ, g = .con Γ ∧ ((∃ A, x = .tyS Γ A) ∨ (∃ A, x = .tyL Γ A))
  | _, _ => False

/-- `Tm Γ A`: the sections of `A`. -/
def gjaMemTm : List GjaV → GjaV → Prop
  | [g, a], x => ∃ Γ, g = .con Γ ∧
      ((∃ A, a = .tyS Γ A ∧ ∃ t, x = .tmS Γ A t) ∨ (∃ A, a = .tyL Γ A ∧ ∃ t, x = .tmL Γ A t))
  | _, _ => False

/-- `Fam Γ A`: the types over `Γ.A`. -/
def gjaMemFam : List GjaV → GjaV → Prop
  | [g, a], x => ∃ Γ, gjaOp 14 [g, a] = .con Γ ∧ ((∃ A, x = .tyS Γ A) ∨ (∃ A, x = .tyL Γ A))
  | _, _ => False

/-- **The sorts of the model**: `Con` (0), `Sub Γ Δ` (1), `Ty Γ` (2),
`Tm Γ A` (3) and `Fam Γ A` (71). -/
def gjaMem (S : Nat) : List GjaV → GjaV → Prop :=
  if S = 0 then gjaMemCon else if S = 1 then gjaMemSub else if S = 2 then gjaMemTy
  else if S = 3 then gjaMemTm else if S = 71 then gjaMemFam else fun _ _ => False

theorem gjaMem_0 : gjaMem 0 = gjaMemCon := rfl
theorem gjaMem_1 : gjaMem 1 = gjaMemSub := rfl
theorem gjaMem_2 : gjaMem 2 = gjaMemTy := rfl
theorem gjaMem_3 : gjaMem 3 = gjaMemTm := rfl
theorem gjaMem_71 : gjaMem 71 = gjaMemFam := rfl

/-- **The normalizing model of the type theory.** -/
noncomputable def gjaModel : SetModel GjaV := ⟨gjaMem, gjaOp⟩

theorem gjaModel_mem : gjaModel.mem = gjaMem := rfl
theorem gjaModel_op : gjaModel.toModel.op = gjaOp := rfl
theorem gjaModel_op' : gjaModel.op = gjaOp := rfl

theorem gjaArgsIn_cons (A : Srt) (Δ : Ctx) (η xs : List GjaV) :
    gjaModel.argsIn (A :: Δ) η xs ↔
      ∃ x xs', xs = x :: xs' ∧ gjaModel.inSort A η x ∧ gjaModel.argsIn Δ η xs' := by
  cases xs with
  | nil => simp [SetModel.argsIn]
  | cons x xs =>
    show (gjaModel.inSort A η x ∧ gjaModel.argsIn Δ η xs) ↔ _
    constructor
    · intro h
      exact ⟨x, xs, rfl, h⟩
    · rintro ⟨y, ys, h, h'⟩
      cases h
      exact h'

theorem gjaArgsIn_nil (η xs : List GjaV) : gjaModel.argsIn [] η xs ↔ xs = [] := by
  cases xs <;> simp [SetModel.argsIn]

/-! ## Checking the declarations -/

/-- Unfold the syntax of `TT.pres`, evaluate in the model, compute the operations. -/
macro "gja_eval" : tactic => `(tactic| simp only [Nat.reduceAdd, SetModel.inSort, SetModel.ev,
  gjaModel_mem, gjaModel_op, gjaModel_op', Model.ev_op, Model.ev_var, Model.evL_cons, Model.evL_nil,
  List.getD_cons_zero, List.getD_cons_succ, gjaOp_4, gjaOp_5, gjaOp_9, gjaOp_12, gjaOp_14, gjaOp_15,
  gjaOp_16, gjaOp_17, gjaOp_21, gjaOp_22, gjaOp_26, gjaOp_27, gjaOp_28, gjaOp_31, gjaOp_35, gjaOp_37,
  gjaOp_39, gjaOp_40, gjaOp_41, gjaOp_42, gjaOp_48, gjaOp_50, gjaOp_51, gjaOp_54, gjaOp_58, gjaOp_60,
  gjaOp_62, gjaOp_65, gjaOp_68, gjaOpId, gjaOpComp, gjaOpTySub, gjaOpTmSub, gjaOpExt, gjaOpP, gjaOpQ,
  gjaOpPair, gjaOpEmp, gjaOpEps, gjaOpPi, gjaOpLam, gjaOpApp, gjaOpLift, gjaOpSg, gjaOpApl, gjaOpSgTy,
  gjaOpPr, gjaOpFst, gjaOpSnd, gjaOpBool, gjaOpTrue, gjaOpFalse, gjaOpIf, gjaOpU, gjaOpEl, gjaOpPiC,
  gjaOpSgC, gjaOpBoolC, gjaCon_con, gjaTyCase_S, gjaTyCase_L, gjaSub_sub, gjaTmS_tm, gjaTmL_tm,
  gjaBind_some, gjaGetD_some,
  Examples.CwF.Con, Examples.CwF.Sub, Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS,
  Examples.CwF.compS, Examples.CwF.tySub, Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS,
  Examples.CwF.qS, Examples.CwF.pair, Examples.TT.emp, Examples.TT.epsS, Examples.TT.piTy,
  Examples.TT.lamTm, Examples.TT.appTm, Examples.TT.liftS, Examples.TT.sgS, Examples.TT.aplTm,
  Examples.TT.sgTy, Examples.TT.prTm, Examples.TT.fstTm, Examples.TT.sndTm, Examples.TT.boolTy,
  Examples.TT.trueTm, Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.uTy, Examples.TT.elTy,
  Examples.TT.piCode, Examples.TT.sgCode, Examples.TT.boolCode, Examples.TT.famS, Examples.TT.e01,
  Examples.TT.aSig3, Examples.TT.aSig4, Examples.TT.bLift4, Examples.TT.boolE, Examples.TT.sgB,
  Examples.TT.elE, Examples.TT.aSigU, Examples.TT.bLiftU, Examples.TT.cLift, Examples.TT.cAt])

/-- The same, in a hypothesis, followed by the full simplifier. -/
macro "gja_hyp " h:ident : tactic => `(tactic| simp [SetModel.inSort, SetModel.ev, gjaModel_mem,
  gjaModel_op, gjaModel_op', gjaMem_0, gjaMem_1, gjaMem_2, gjaMem_3, gjaMem_71, gjaMemCon, gjaMemSub,
  gjaMemTy, gjaMemTm, gjaMemFam, gjaOp_4, gjaOp_5, gjaOp_9, gjaOp_12, gjaOp_14, gjaOp_15, gjaOp_16,
  gjaOp_17, gjaOp_21, gjaOp_22, gjaOp_26, gjaOp_27, gjaOp_28, gjaOp_31, gjaOp_35, gjaOp_37, gjaOp_39,
  gjaOp_40, gjaOp_41, gjaOp_42, gjaOp_48, gjaOp_50, gjaOp_51, gjaOp_54, gjaOp_58, gjaOp_60, gjaOp_62,
  gjaOp_65, gjaOp_68, gjaOpId, gjaOpComp, gjaOpTySub, gjaOpTmSub, gjaOpExt, gjaOpP, gjaOpQ, gjaOpPair,
  gjaOpEmp, gjaOpEps, gjaOpPi, gjaOpLam, gjaOpApp, gjaOpLift, gjaOpSg, gjaOpApl, gjaOpSgTy, gjaOpPr,
  gjaOpFst, gjaOpSnd, gjaOpBool, gjaOpTrue, gjaOpFalse, gjaOpIf, gjaOpU, gjaOpEl, gjaOpPiC, gjaOpSgC,
  gjaOpBoolC, gjaCon_con, gjaTyCase_S, gjaTyCase_L, gjaSub_sub, gjaTmS_tm, gjaTmL_tm, gjaBind_some,
  gjaGetD_some, Examples.CwF.Con, Examples.CwF.Sub, Examples.CwF.Ty, Examples.CwF.TmS,
  Examples.CwF.idS, Examples.CwF.compS, Examples.CwF.tySub, Examples.CwF.tmSub, Examples.CwF.ext,
  Examples.CwF.pS, Examples.CwF.qS, Examples.CwF.pair, Examples.TT.emp, Examples.TT.epsS,
  Examples.TT.piTy, Examples.TT.lamTm, Examples.TT.appTm, Examples.TT.liftS, Examples.TT.sgS,
  Examples.TT.aplTm, Examples.TT.sgTy, Examples.TT.prTm, Examples.TT.fstTm, Examples.TT.sndTm,
  Examples.TT.boolTy, Examples.TT.trueTm, Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.uTy,
  Examples.TT.elTy, Examples.TT.piCode, Examples.TT.sgCode, Examples.TT.boolCode, Examples.TT.famS,
  Examples.TT.e01, Examples.TT.aSig3, Examples.TT.aSig4, Examples.TT.bLift4, Examples.TT.boolE,
  Examples.TT.sgB, Examples.TT.elE, Examples.TT.aSigU, Examples.TT.bLiftU, Examples.TT.cLift,
  Examples.TT.cAt] at $h:ident)

/-- Introduce an environment of a declaration's context and take it apart, one
entry at a time; a type entry is small or large, which splits the goal. -/
macro "gja_intro" : tactic => `(tactic| (
  intro ρ h
  simp only [SetModel.inCtx, Examples.CwF.pairCtx, Examples.TT.piCtx, Examples.TT.liftCtx,
    Examples.TT.subCtx, Examples.TT.codeCtx, Examples.TT.codeSubCtx, Examples.TT.ifCtx4,
    Examples.TT.ifCtx, Examples.TT.ifSubCtx, List.cons_append, List.nil_append] at h
  repeat (all_goals (
    rw [gjaArgsIn_cons] at h
    obtain ⟨_, _, he, hx, h⟩ := h
    subst he
    gja_hyp hx
    first
      | (obtain ⟨_, he⟩ | ⟨_, he⟩ := hx <;> subst he)
      | (obtain ⟨_, he⟩ := hx; subst he)))
  all_goals (rw [gjaArgsIn_nil] at h; subst h)))

/-- Close a membership goal whose arguments are computed. -/
macro "gja_close" : tactic => `(tactic| (
  dsimp only [gjaMem_0, gjaMem_1, gjaMem_2, gjaMem_3, gjaMemCon, gjaMemSub, gjaMemTy, gjaMemTm]
  first
    | exact ⟨_, rfl, _, rfl, _, rfl⟩
    | exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩
    | exact ⟨_, rfl, Or.inr ⟨_, rfl⟩⟩
    | exact ⟨_, rfl, Or.inl ⟨_, rfl, _, rfl⟩⟩
    | exact ⟨_, rfl, Or.inr ⟨_, rfl, _, rfl⟩⟩
    | exact ⟨_, rfl⟩))

/-- An operation declaration. -/
macro "gja_op" : tactic => `(tactic| (gja_intro; all_goals gja_eval; all_goals gja_close))

/-- An axiom whose two sides compute to the same value. -/
macro "gja_ax" : tactic =>
  `(tactic| (gja_intro; all_goals gja_eval; all_goals exact ⟨by gja_close, by first | rfl | trivial⟩))

set_option maxHeartbeats 8000000 in
/-- **The normalizing model satisfies all 73 declarations of the type theory.** -/
theorem gjaModel_isModel : gjaModel.IsModel Examples.TT.pres := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | (cases hk)
    | (simp [Examples.TT.pres, Examples.CwF.pres, Examples.TT.extra, Examples.TT.extraCwF,
        Examples.TT.extraTT] at hk)
  · trivial   -- 0  Con
  · trivial   -- 1  Sub
  · trivial   -- 2  Ty
  · trivial   -- 3  Tm
  · gja_op    -- 4  id
  · gja_op    -- 5  ∘
  · gja_ax    -- 6
  · gja_ax    -- 7
  · gja_ax    -- 8
  · gja_op    -- 9  A[σ]
  · gja_ax    -- 10
  · gja_ax    -- 11
  · gja_op    -- 12 t[σ]
  · gja_ax    -- 13
  · gja_op    -- 14 Γ.A
  · gja_op    -- 15 p
  · gja_op    -- 16 q
  · gja_op    -- 17 ⟨σ, t⟩
  · gja_ax    -- 18
  · gja_ax    -- 19
  · gja_ax    -- 20
  · gja_op    -- 21 ◇
  · gja_op    -- 22 ε
  · gja_ax    -- 23 σ = ε
  · gja_ax    -- 24
  · gja_ax    -- 25
  · gja_op    -- 26 Π
  · gja_op    -- 27 λ
  · gja_op    -- 28 app
  · gja_ax    -- 29 β
  · gja_ax    -- 30 η
  · gja_op    -- 31 σ↑
  · gja_ax    -- 32
  · gja_ax    -- 33
  · gja_ax    -- 34
  · gja_op    -- 35 ⟨u⟩
  · gja_ax    -- 36
  · gja_op    -- 37 t · u
  · gja_ax    -- 38
  · gja_op    -- 39 Σ
  · gja_op    -- 40 (x, y)
  · gja_op    -- 41 fst
  · gja_op    -- 42 snd
  · gja_ax    -- 43
  · gja_ax    -- 44
  · gja_ax    -- 45
  · gja_ax    -- 46
  · gja_ax    -- 47
  · gja_op    -- 48 Bool
  · gja_ax    -- 49
  · gja_op    -- 50 true
  · gja_op    -- 51 false
  · gja_ax    -- 52
  · gja_ax    -- 53
  · gja_op    -- 54 if
  · gja_ax    -- 55
  · gja_ax    -- 56
  · gja_ax    -- 57
  · gja_op    -- 58 U
  · gja_ax    -- 59
  · gja_op    -- 60 El
  · gja_ax    -- 61
  · gja_op    -- 62 π
  · gja_ax    -- 63 El (π a b) = Π (El a) (El b)
  · gja_ax    -- 64
  · gja_op    -- 65 σ
  · gja_ax    -- 66 El (σ a b) = Σ (El a) (El b)
  · gja_ax    -- 67
  · gja_op    -- 68 bool
  · gja_ax    -- 69
  · gja_ax    -- 70
  · trivial   -- 71 Fam
  · intro ρ _ x; exact Iff.rfl   -- 72 Fam Γ A = Ty (Γ.A)

/-- Every judgement derivable in the type theory holds in the normalizing model. -/
theorem gjaModel_sound {J : Judgement} (h : Derivable Examples.TT.pres J) : gjaModel.Holds J :=
  SetModel.gat_sound_of_WF Examples.TT.pres_wf gjaModel_isModel h

end Gat
end TreeCalculus

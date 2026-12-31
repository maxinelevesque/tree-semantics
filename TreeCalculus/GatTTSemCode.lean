/-
# A small universe of finite types, without induction-recursion

The set model of the type theory `TT.pres` (`GatTTSem`) needs a Tarski
universe: a type `U` of codes, closed under `π`, `σ` and `bool`, with a
decoding `El` into the same Lean universe as the other types of the model,
such that `El (π a b)` *is* the dependent function type `(x : El a) → El (b x)`.
The usual definition of such a universe is inductive-recursive (the codes of
`π a b` take a family `b` indexed by `El a`), which Lean does not have, and
the encoding by an inductive family `Code : Type → Type 1` puts `U` one
universe too high.

Here every type in the universe is finite, so the family of a code can be
indexed by a fixed type `TsIdx` of finitely branching trees, into which every
decoded type injects. A code is `bool`, `pi a b` or `sg a b` with
`b : TsIdx → TsCode`, an ordinary inductive type in `Type`. Its
interpretation (`tsInterp`) is a finite type with an injective encoding into
`TsIdx`, a complete list of its elements and a default element; the
interpretation of `pi a b` is `(x : El a) → El (b (enc x))`, and functions
on a finite domain are encoded by the list of the codes of their values. The
encoding has a left inverse `tsDec` (by choice), so a family over `El a` given
as a Lean function `B` becomes the code family `fun i => B (tsDec i)`, and

  `tsDecode (pi c (fun i => B (tsDec c i))) = ((x : tsDecode c) → tsDecode (B x))`

(`tsDecode_piDec`), an equality of types, which is what the model's
`El (π a b) = Π (El a) (El b)` asks for. Likewise for `sg`.

* `TsIdx`, `TsCode`               indices and codes
* `TsFin`, `tsBoolFin`, `tsPiFin`, `tsSgFin`   finite types with an injection into `TsIdx`
* `tsFuns`, `tsFuns_complete`     all dependent functions on a finite domain
* `tsInterp`, `tsDecode`, `tsEnc`, `tsDec`, **`tsDec_enc`**
* **`tsDecode_piDec`**, **`tsDecode_sgDec`**   the decoding of `π` and `σ` at a family given by a
                                  Lean function

Not proved here. Anything about the universe beyond what the model uses:
in particular no universe of infinite types (there are no natural numbers in
`TT.pres`), and the codes are not canonical (`pi a b` depends on `b` off the
image of the encoding, so codes with the same decoding may differ).
-/

namespace TreeCalculus
namespace Gat

/-- **Indices**: finitely branching trees, a type into which every type of the
universe injects. -/
inductive TsIdx : Type where
  | node : List TsIdx → TsIdx

instance : Inhabited TsIdx := ⟨.node []⟩

/-- **Codes** of the small universe: the booleans, and dependent products and
sums whose family is indexed by `TsIdx` (only its values on the image of the
encoding of the domain matter). -/
inductive TsCode : Type where
  | bool : TsCode
  | pi : TsCode → (TsIdx → TsCode) → TsCode
  | sg : TsCode → (TsIdx → TsCode) → TsCode

instance : Inhabited TsCode := ⟨.bool⟩

/-- A finite type with an injective encoding into `TsIdx`, a complete list of
its elements and an element. -/
structure TsFin : Type 1 where
  T : Type
  enc : T → TsIdx
  enc_inj : ∀ x y, enc x = enc y → x = y
  all : List T
  mem_all : ∀ x, x ∈ all
  dflt : T

/-! ## All functions on a finite domain -/

open Classical in
/-- All dependent functions agreeing with `d` off the list `L`, choosing for
each point of `L` among the given values. -/
noncomputable def tsFuns {A : Type} {B : A → Type} (d : ∀ x, B x) (l : ∀ x, List (B x)) :
    List A → List ((x : A) → B x)
  | [] => [d]
  | a :: L => (l a).flatMap fun y => (tsFuns d l L).map fun g =>
      fun x => if h : x = a then cast (congrArg B h).symm y else g x

open Classical in
/-- Every function agrees on `L` with one in `tsFuns d l L`, when each list
`l x` is complete. -/
theorem tsFuns_complete {A : Type} {B : A → Type} (d : ∀ x, B x) (l : ∀ x, List (B x))
    (hl : ∀ x y, y ∈ l x) :
    ∀ (L : List A) (f : (x : A) → B x), ∃ g ∈ tsFuns d l L, ∀ x ∈ L, g x = f x
  | [], _ => ⟨d, by simp [tsFuns], fun x hx => by simp at hx⟩
  | a :: L, f => by
    obtain ⟨g, hg, hgf⟩ := tsFuns_complete d l hl L f
    refine ⟨fun x => if h : x = a then cast (congrArg B h).symm (f a) else g x, ?_, ?_⟩
    · simp only [tsFuns, List.mem_flatMap, List.mem_map]
      exact ⟨f a, hl a (f a), g, hg, rfl⟩
    · intro x hx
      by_cases h : x = a
      · subst h
        simp
      · simp only [h, dite_false]
        exact hgf x (by simpa [h] using hx)

/-- Equal images of a list under two functions: the functions agree on it. -/
theorem tsMap_eq {α β : Type} {f g : α → β} :
    ∀ {l : List α}, l.map f = l.map g → ∀ x ∈ l, f x = g x
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact tsMap_eq h.2 x hx

/-! ## The finite types of the universe -/

/-- The booleans. -/
def tsBoolFin : TsFin where
  T := Bool
  enc b := if b then .node [.node []] else .node []
  enc_inj := by
    intro x y h
    cases x <;> cases y <;> simp_all
  all := [false, true]
  mem_all := by intro x; cases x <;> simp
  dflt := false

/-- Dependent functions `(x : A) → B (enc x)`, encoded by the list of the
codes of their values on the elements of `A`. -/
noncomputable def tsPiFin (A : TsFin) (B : TsIdx → TsFin) : TsFin where
  T := (x : A.T) → (B (A.enc x)).T
  enc f := .node (A.all.map fun x => (B (A.enc x)).enc (f x))
  enc_inj := by
    intro f g h
    simp only [TsIdx.node.injEq] at h
    funext x
    exact (B (A.enc x)).enc_inj _ _ (tsMap_eq h x (A.mem_all x))
  all := tsFuns (fun x => (B (A.enc x)).dflt) (fun x => (B (A.enc x)).all) A.all
  mem_all := by
    intro f
    obtain ⟨g, hg, hgf⟩ :=
      tsFuns_complete _ _ (fun x => (B (A.enc x)).mem_all) A.all f
    have : g = f := funext fun x => hgf x (A.mem_all x)
    exact this ▸ hg
  dflt := fun x => (B (A.enc x)).dflt

/-- Dependent pairs `(x : A) × B (enc x)`. -/
def tsSgFin (A : TsFin) (B : TsIdx → TsFin) : TsFin where
  T := (x : A.T) × (B (A.enc x)).T
  enc p := .node [A.enc p.1, (B (A.enc p.1)).enc p.2]
  enc_inj := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [TsIdx.node.injEq, List.cons.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    obtain rfl := A.enc_inj _ _ h1
    obtain rfl := (B (A.enc x)).enc_inj _ _ h2
    rfl
  all := A.all.flatMap fun x => (B (A.enc x)).all.map fun y => ⟨x, y⟩
  mem_all := by
    rintro ⟨x, y⟩
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨x, A.mem_all x, y, (B (A.enc x)).mem_all y, rfl⟩
  dflt := ⟨A.dflt, (B (A.enc A.dflt)).dflt⟩

/-- **The interpretation of a code**, by structural recursion. -/
noncomputable def tsInterp : TsCode → TsFin :=
  fun c => TsCode.rec (motive := fun _ => TsFin) tsBoolFin
    (fun _ _ ia ib => tsPiFin ia ib) (fun _ _ ia ib => tsSgFin ia ib) c

/-- **The decoding `El`** of a code: a type in `Type`. -/
noncomputable def tsDecode (c : TsCode) : Type := (tsInterp c).T

/-- The encoding of the elements of a decoded type. -/
noncomputable def tsEnc (c : TsCode) : tsDecode c → TsIdx := (tsInterp c).enc

theorem tsEnc_inj (c : TsCode) {x y : tsDecode c} (h : tsEnc c x = tsEnc c y) : x = y :=
  (tsInterp c).enc_inj x y h

/-- An element of each decoded type. -/
noncomputable def tsDflt (c : TsCode) : tsDecode c := (tsInterp c).dflt

/-- A left inverse of the encoding, by choice. -/
noncomputable def tsDec (c : TsCode) (i : TsIdx) : tsDecode c :=
  open Classical in
  if h : ∃ x, tsEnc c x = i then h.choose else tsDflt c

/-- **`dec ∘ enc = id`.** -/
theorem tsDec_enc (c : TsCode) (x : tsDecode c) : tsDec c (tsEnc c x) = x := by
  have h : ∃ y, tsEnc c y = tsEnc c x := ⟨x, rfl⟩
  unfold tsDec
  split
  · rename_i h'
    exact tsEnc_inj c h'.choose_spec
  · exact absurd h ‹_›

theorem tsDecode_bool : tsDecode .bool = Bool := rfl

theorem tsDecode_pi (a : TsCode) (b : TsIdx → TsCode) :
    tsDecode (.pi a b) = ((x : tsDecode a) → tsDecode (b (tsEnc a x))) := rfl

theorem tsDecode_sg (a : TsCode) (b : TsIdx → TsCode) :
    tsDecode (.sg a b) = ((x : tsDecode a) × tsDecode (b (tsEnc a x))) := rfl

/-- **The decoding of `π` at a family given by a Lean function** is the
dependent function type. -/
theorem tsDecode_piDec (c : TsCode) (B : tsDecode c → TsCode) :
    tsDecode (.pi c fun i => B (tsDec c i)) = ((x : tsDecode c) → tsDecode (B x)) := by
  have h : (fun x => tsDecode (B (tsDec c (tsEnc c x)))) = fun x => tsDecode (B x) :=
    funext fun x => by rw [tsDec_enc]
  exact congrArg (fun F : tsDecode c → Type => (x : tsDecode c) → F x) h

/-- **The decoding of `σ` at a family given by a Lean function** is the
dependent pair type. -/
theorem tsDecode_sgDec (c : TsCode) (B : tsDecode c → TsCode) :
    tsDecode (.sg c fun i => B (tsDec c i)) = ((x : tsDecode c) × tsDecode (B x)) := by
  have h : (fun x => tsDecode (B (tsDec c (tsEnc c x)))) = fun x => tsDecode (B x) :=
    funext fun x => by rw [tsDec_enc]
  exact congrArg (fun F : tsDecode c → Type => (x : tsDecode c) × F x) h

end Gat
end TreeCalculus

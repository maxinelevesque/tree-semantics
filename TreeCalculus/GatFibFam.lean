/-
# A fibred realized model with transports that move elements

An instance of the fibred notion of `GatFib` for a small generalized algebraic
theory of families, in which a universe has two codes that are isomorphic but
not equal, and the transport between their element sorts is a program that
changes the elements.

**The theory** (`gprFam`, fifteen declarations, well formed: `gprFam_wf`).
Sorts `U`, `El (a : U)` and `B`; codes `bool, bool' : U`; elements
`tt, ff : El bool` and `tt', ff' : El bool'`; `yes, no : B`; a dependent
operation `neg (a : U) (x : El a) : El a` with the axiom
`neg a (neg a x) = x`; and an equality test `eq (a : U) (x y : El a) : B`
with the axiom `eq a x x = yes`.

**The model** (`gprModel`). Values are trees. Codes: `bool = △` and
`bool' = △△`. `El bool = {tt, ff}` (the trees `△△` and `△`) and
`El bool' = {△ △ tt, △ △ ff}`, a tagged copy: the two element sorts are
disjoint sets of trees. The judgemental layer is equality on these sets.
* A path in `U` from `c` to `c'` is an isomorphism `fork f g` of element
  sorts: programs `f`, `g` that compute the canonical bijection
  `El c ≅ El c'` (keep the boolean, change the tag) and its inverse
  (`gprIso`). There is a path from `bool` to `bool'`, `gprTagIso`, though the
  codes are different trees. Paths are compared extensionally on the element
  sorts only, so there are many realizers of one path (any programs with this
  behaviour).
* A path of arguments of `El` from `[c]` to `[c']` carries a path of `U`;
  a path in `El` from `x` to `y` over it exists exactly when `y` is the image
  of `x`. `B` has only trivial paths.
* The transport of `El` (`gprLiftR 1`) applies the forward program of the
  path of codes: it moves `tt ∈ El bool` to `△ △ tt ∈ El bool'`
  (`gprLift_moves`, also run by the kernel, `gprLift_kernel`).
* Inverse and composite paths of `U` are computed by programs that build new
  programs at run time (`gprIsoSwapT`, `gprIsoCompT`, by currying).

`gprModel_isFModel`: it is a fibred realized model of `gprFam`.

**What soundness gives here.**
* `gprFam_invariant`: for every derivable `Γ ⊢ t : B`, the value of `t` is the
  same at the two ends of any path of environments. In particular
  (`gprFam_bool_iso`) every term `a : U, x : El a ⊢ t : B` of the theory takes
  the same value at `(bool, tt)` and at `(bool', tt')` (and at `ff`, `ff'`):
  no term tells the two codes apart, though they are different values and the
  judgemental layer alone does not relate them (`gprCodeB_ne`).
* `gprNeg_realizer_kernel`: the realizer that `realize` extracts from the
  derivation of `a : U, x : El a ⊢ neg a x : El a`, run by the kernel on the
  path `(bool, tt) ⇝ (bool', tt')`, returns the path over `gprTagIso` from
  `neg bool tt = ff` to `neg bool' tt' = ff'`.

**The fibred conditions have content.** An operation `isBool : U → B` that is
`yes` at `bool` and `no` at `bool'` satisfies the judgemental conditions, but
no tree realizes it in the fibred sense (`gprIsBool_not_realized`): it does
not respect the path between the codes.

**What a PER-style realized model cannot do** (`gprGr_no_path`). In any
`GrModel` of `gprFam` in which `tt` is an element of `El bool` but not of
`El bool'`, no tree realizes `bool = bool'` in `U`: there, a realized equality
of arguments transports realizers but keeps the elements.

* `gprFam`, **`gprFam_wf`**, `gprModel`, **`gprModel_isFModel`**
* `gprIso`, `gprTagIso`, `gprIso_tag`, **`gprLift_moves`**, `gprLift_kernel`
* **`gprFam_invariant`**, **`gprFam_bool_iso`**, `gprNeg_check`, `gprNeg_realizer_kernel`
* **`gprIsBool_not_realized`**, **`gprGr_no_path`**

Not proved here. This is a small theory of families, not the type theory
`TT.pres`: no contexts and substitutions of a category with families, no Π, Σ
or a universe closed under them. Extending the model would need a code for
every type former with the canonical isomorphisms between isomorphic codes
computed by programs (for Π, conjugation by the isomorphisms of domain and
codomain), which is not done. Paths of `U` are only the canonical
isomorphisms: the `not` automorphism of `Bool` is not a path. With it the
reading of `GatFib` would weaken (a term's realizer picks the path of its
sort's arguments entry by entry, so `eq` would not be realized: the two
arguments of `eq` could be transported along different automorphisms); a
universe with automorphisms needs the coherent (groupoid) reading, not given.
So proof relevance here is intensional: the realizers of a path of `U` are
many different programs with one behaviour.
-/
import TreeCalculus.GatFib

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Codes, elements, canonical maps -/

/-- The code of `Bool`. -/
def gprCodeB : Tree := .leaf
/-- The code of the tagged copy `Bool'`. -/
def gprCodeT : Tree := .stem .leaf

/-- The tag of an element of `Bool'`: `△ △ x`. -/
def gprTag (x : Tree) : Tree := .fork .leaf x

/-- The codes. -/
abbrev gprCode (c : Tree) : Prop := c = gprCodeB ∨ c = gprCodeT

/-- The elements of the sort coded by `c`. -/
abbrev gprEl (c x : Tree) : Prop :=
  (c = gprCodeB ∧ (x = tt ∨ x = ff)) ∨ (c = gprCodeT ∧ (x = gprTag tt ∨ x = gprTag ff))

/-- The boolean an element stands for. -/
def gprDec (x : Tree) : Bool := decide (x = tt) || decide (x = gprTag tt)

/-- The element of the sort coded by `c` standing for `b`. -/
def gprEnc (c : Tree) (b : Bool) : Tree :=
  if c = gprCodeT then gprTag (if b then tt else ff) else (if b then tt else ff)

/-- The canonical map into the sort coded by `c'`: keep the boolean. -/
def gprCan (c' x : Tree) : Tree := gprEnc c' (gprDec x)

/-- Negation in the sort coded by `c`. -/
def gprNeg (c x : Tree) : Tree := gprEnc c (!gprDec x)

theorem gprCodeB_ne : gprCodeB ≠ gprCodeT := by decide

theorem gprEl_code {c x : Tree} (h : gprEl c x) : gprCode c := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gprEl_enc {c : Tree} (hc : gprCode c) (b : Bool) : gprEl c (gprEnc c b) := by
  rcases hc with rfl | rfl <;> cases b <;> decide

theorem gprDec_enc {c : Tree} (hc : gprCode c) (b : Bool) : gprDec (gprEnc c b) = b := by
  rcases hc with rfl | rfl <;> cases b <;> decide

theorem gprEnc_dec {c x : Tree} (h : gprEl c x) : gprEnc c (gprDec x) = x := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

theorem gprCan_self {c x : Tree} (h : gprEl c x) : gprCan c x = x := gprEnc_dec h

theorem gprEl_can {c' : Tree} (hc : gprCode c') (x : Tree) : gprEl c' (gprCan c' x) :=
  gprEl_enc hc _

theorem gprCan_can {c' : Tree} (hc : gprCode c') (c'' x : Tree) :
    gprCan c'' (gprCan c' x) = gprCan c'' x := by
  unfold gprCan
  rw [gprDec_enc hc]

theorem gprCan_inj {c c' x y : Tree} (hx : gprEl c x) (hy : gprEl c y) (hc : gprCode c')
    (h : gprCan c' x = gprCan c' y) : x = y := by
  revert h
  rcases hc with rfl | rfl <;>
    rcases hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hy with ⟨h1, rfl | rfl⟩ | ⟨h1, rfl | rfl⟩ <;> first | decide | (exfalso; revert h1; decide)

theorem gprNeg_mem {c x : Tree} (h : gprEl c x) : gprEl c (gprNeg c x) :=
  gprEl_enc (gprEl_code h) _

theorem gprNeg_neg {c x : Tree} (h : gprEl c x) : gprNeg c (gprNeg c x) = x := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

theorem gprNeg_can {c c' x : Tree} (h : gprEl c x) (hc : gprCode c') :
    gprNeg c' (gprCan c' x) = gprCan c' (gprNeg c x) := by
  rcases hc with rfl | rfl <;> rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

/-! ## Isomorphisms of element sorts, as programs -/

/-- `x ↦ K x`: a constant program. -/
def gprK (c : Tree) : Tree := .fork .leaf c

theorem gprK_eval (c z : Tree) : Eval (gprK c) z c := Eval.k c z

/-- **Paths of `U`**: `e = fork f g` with `f` computing the canonical map
`El c → El c'` on `El c` and `g` the canonical map back on `El c'`. -/
def gprIso (c c' e : Tree) : Prop :=
  gprCode c ∧ gprCode c' ∧ ∃ f g, e = .fork f g ∧
    (∀ x, gprEl c x → Eval f x (gprCan c' x)) ∧ (∀ y, gprEl c' y → Eval g y (gprCan c y))

/-- The identity isomorphism. -/
def gprIdIso : Tree := .fork idT idT

theorem gprIso_id {c : Tree} (hc : gprCode c) : gprIso c c gprIdIso := by
  refine ⟨hc, hc, idT, idT, rfl, ?_, ?_⟩
  · intro x hx
    rw [gprCan_self hx]
    exact idT_eval x
  · intro y hy
    rw [gprCan_self hy]
    exact idT_eval y

/-- Swapping the two programs of an isomorphism. -/
def gprIsoSwapT : Tree := pairT sndT fstT

theorem gprIso_symm {c c' e : Tree} (h : gprIso c c' e) :
    ∃ e', Eval gprIsoSwapT e e' ∧ gprIso c' c e' := by
  obtain ⟨hc, hc', f, g, rfl, hf, hg⟩ := h
  exact ⟨.fork g f, pairT_eval (sndT_eval _ _) (fstT_eval _ _), hc', hc, g, f, rfl, hg, hf⟩

/-- The body of run-time composition: `fork (fork f g) x ↦ g (f x)`. -/
def gprCmpBody : Tree := RObj.apT (compT sndT fstT) (RObj.apT (compT fstT fstT) sndT)

/-- Run-time composition: `fork f g ↦` a program computing `g ∘ f`. -/
def gprCmpT : Tree := curryT gprCmpBody

theorem gprCmpBody_eval {f g x y z : Tree} (hf : Eval f x y) (hg : Eval g y z) :
    Eval gprCmpBody (.fork (.fork f g) x) z :=
  RObj.apT_eval (compT_eval (fstT_eval _ _) (sndT_eval _ _))
    (RObj.apT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _)) (sndT_eval _ _) hf) hg

theorem gprCmpAt_eval {f g x y z : Tree} (hf : Eval f x y) (hg : Eval g y z) :
    Eval (curryAt gprCmpBody (.fork f g)) x z :=
  (curry_beta _ _ _ _).2 (gprCmpBody_eval hf hg)

/-- Composing two isomorphisms at run time: `fork (fork f₁ g₁) (fork f₂ g₂)`
gives `fork (f₂ ∘ f₁) (g₁ ∘ g₂)`. -/
def gprIsoCompT : Tree :=
  pairT (compT gprCmpT (pairT (compT fstT fstT) (compT fstT sndT)))
    (compT gprCmpT (pairT (compT sndT sndT) (compT sndT fstT)))

theorem gprIso_comp {c c' c'' e₁ e₂ : Tree} (h₁ : gprIso c c' e₁) (h₂ : gprIso c' c'' e₂) :
    ∃ e, Eval gprIsoCompT (.fork e₁ e₂) e ∧ gprIso c c'' e := by
  obtain ⟨hc, hc', f₁, g₁, rfl, hf₁, hg₁⟩ := h₁
  obtain ⟨-, hc'', f₂, g₂, rfl, hf₂, hg₂⟩ := h₂
  refine ⟨.fork (curryAt gprCmpBody (.fork f₁ f₂)) (curryAt gprCmpBody (.fork g₂ g₁)), ?_,
    hc, hc'', _, _, rfl, ?_, ?_⟩
  · exact pairT_eval
      (compT_eval (pairT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _))
        (compT_eval (sndT_eval _ _) (fstT_eval _ _))) (curry_eval _ _))
      (compT_eval (pairT_eval (compT_eval (sndT_eval _ _) (sndT_eval _ _))
        (compT_eval (fstT_eval _ _) (sndT_eval _ _))) (curry_eval _ _))
  · intro x hx
    have h2 := hf₂ _ (gprEl_can hc' x)
    rw [gprCan_can hc'] at h2
    exact gprCmpAt_eval (hf₁ x hx) h2
  · intro y hy
    have h2 := hg₁ _ (gprEl_can hc' y)
    rw [gprCan_can hc'] at h2
    exact gprCmpAt_eval (hg₂ y hy) h2

/-- **The isomorphism `Bool ≅ Bool'`**: tag, and untag. -/
def gprTagIso : Tree := .fork (pairT (gprK .leaf) idT) sndT

theorem gprIso_tag : gprIso gprCodeB gprCodeT gprTagIso := by
  refine ⟨Or.inl rfl, Or.inr rfl, _, _, rfl, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨-, rfl | rfl⟩ | ⟨h, -⟩
    · rw [show gprCan gprCodeT tt = gprTag tt by decide]
      exact pairT_eval (gprK_eval _ _) (idT_eval _)
    · rw [show gprCan gprCodeT ff = gprTag ff by decide]
      exact pairT_eval (gprK_eval _ _) (idT_eval _)
    · exact absurd h gprCodeB_ne
  · intro y hy
    rcases hy with ⟨h, -⟩ | ⟨-, rfl | rfl⟩
    · exact absurd h.symm gprCodeB_ne
    · rw [show gprCan gprCodeB (gprTag tt) = tt by decide]
      exact sndT_eval _ _
    · rw [show gprCan gprCodeB (gprTag ff) = ff by decide]
      exact sndT_eval _ _

/-! ## The theory of families -/

/-- The sort `U`. -/
def gprU : Srt := ⟨0, []⟩
/-- The sort `El (var 0)`. -/
def gprElV0 : Srt := ⟨1, [.var 0]⟩
/-- The sort `B`. -/
def gprB : Srt := ⟨2, []⟩
/-- The context `a : U, x : El a`. -/
def gprCtxUX : Ctx := [gprU, gprElV0]
/-- The context `a : U, x : El a, y : El a`. -/
def gprCtxUXY : Ctx := [gprU, gprElV0, gprElV0]

/-- **The theory of families.** 0 `U`, 1 `El (a : U)`, 2 `B`, 3 `bool : U`,
4 `bool' : U`, 5 `tt : El bool`, 6 `ff : El bool`, 7 `tt' : El bool'`,
8 `ff' : El bool'`, 9 `yes : B`, 10 `no : B`, 11 `neg (a : U) (x : El a) : El a`,
12 `neg a (neg a x) = x`, 13 `eq (a : U) (x y : El a) : B`, 14 `eq a x x = yes`. -/
def gprFam : Pres :=
  [.sort [], .sort [gprU], .sort [],
   .op [] gprU, .op [] gprU,
   .op [] ⟨1, [.op 3 []]⟩, .op [] ⟨1, [.op 3 []]⟩,
   .op [] ⟨1, [.op 4 []]⟩, .op [] ⟨1, [.op 4 []]⟩,
   .op [] gprB, .op [] gprB,
   .op gprCtxUX gprElV0,
   .ax gprCtxUX (.op 11 [.var 0, .op 11 [.var 0, .var 1]]) (.var 1) gprElV0,
   .op gprCtxUXY gprB,
   .ax gprCtxUX (.op 13 [.var 0, .var 1, .var 1]) (.op 9 []) gprB]

theorem gprFam_scoped : gprFam.scoped = true := by decide

/-! ### Well-formedness, by derivations the checker accepts -/

/-- `⊢ a : U` (the context `a : U`). -/
def gprDCtxU : Deriv := .teleCons (.sortSym (.argsNil .teleNil)) .teleNil
/-- `a : U ⊢ El a`. -/
def gprDElU : Deriv := .sortSym (.argsCons (.var gprDCtxU) (.argsNil gprDCtxU))
/-- `⊢ a : U, x : El a`. -/
def gprDCtxUX : Deriv := .teleCons (.sortSym (.argsNil .teleNil)) (.teleCons gprDElU .teleNil)
/-- `a : U, x : El a ⊢ El a`. -/
def gprDElUX : Deriv := .sortSym (.argsCons (.var gprDCtxUX) (.argsNil gprDCtxUX))
/-- `⊢ a : U, x : El a, y : El a`. -/
def gprDCtxUXY : Deriv :=
  .teleCons (.sortSym (.argsNil .teleNil)) (.teleCons gprDElU (.teleCons gprDElUX .teleNil))
/-- `⊢ El c` for a constant code `c`. -/
def gprDElC : Deriv := .sortSym (.argsCons (.op (.argsNil .teleNil)) (.argsNil .teleNil))
/-- `a : U, x : El a ⊢ neg a (neg a x) : El a`. -/
def gprDNegNeg : Deriv :=
  .op (.argsCons (.var gprDCtxUX)
    (.argsCons (.op (.argsCons (.var gprDCtxUX) (.argsCons (.var gprDCtxUX) (.argsNil gprDCtxUX))))
      (.argsNil gprDCtxUX)))
/-- `a : U, x : El a ⊢ eq a x x : B`. -/
def gprDEqXX : Deriv :=
  .op (.argsCons (.var gprDCtxUX) (.argsCons (.var gprDCtxUX)
    (.argsCons (.var gprDCtxUX) (.argsNil gprDCtxUX))))

/-- The derivations of the conditions of the fifteen declarations. -/
def gprFamDss : List (List Deriv) :=
  [[.teleNil], [gprDCtxU], [.teleNil],
   [.teleNil, .sortSym (.argsNil .teleNil)], [.teleNil, .sortSym (.argsNil .teleNil)],
   [.teleNil, gprDElC], [.teleNil, gprDElC], [.teleNil, gprDElC], [.teleNil, gprDElC],
   [.teleNil, .sortSym (.argsNil .teleNil)], [.teleNil, .sortSym (.argsNil .teleNil)],
   [gprDCtxUX, gprDElUX],
   [gprDCtxUX, gprDElUX, gprDNegNeg, .var gprDCtxUX],
   [gprDCtxUXY, .sortSym (.argsNil gprDCtxUXY)],
   [gprDCtxUX, .sortSym (.argsNil gprDCtxUX), gprDEqXX, .op (.argsNil gprDCtxUX)]]

/-- **The theory of families is well formed.** -/
theorem gprFam_wf : gprFam.WF := checkPres_sound (dss := gprFamDss) (by decide +kernel)

/-! ## The model -/

/-- Membership in the sorts: codes, elements of `El c`, booleans. -/
def gprMem : Nat → List Tree → Tree → Prop
  | 0, _, x => gprCode x
  | 1, as, x => gprEl (as.getD 0 .leaf) x
  | 2, _, x => x = tt ∨ x = ff
  | _, _, _ => False

/-- The judgemental layer: equality on the sorts. -/
def gprFamRel (S : Nat) (as : List Tree) (x y : Tree) : Prop := x = y ∧ gprMem S as x

/-- The operations. `yes`, `no` are `tt`, `ff`. -/
def gprFamOp : Nat → List Tree → Tree
  | 3, _ => gprCodeB
  | 4, _ => gprCodeT
  | 5, _ => tt
  | 6, _ => ff
  | 7, _ => gprTag tt
  | 8, _ => gprTag ff
  | 9, _ => tt
  | 10, _ => ff
  | 11, as => gprNeg (as.getD 0 .leaf) (as.getD 1 .leaf)
  | 13, as => if as.getD 1 .leaf = as.getD 2 .leaf then tt else ff
  | _, _ => .leaf

/-- Paths of arguments: anything for `U` and `B`; for `El`, a nested pair
carrying an isomorphism of the two codes. -/
def gprFamAr : Nat → List Tree → List Tree → Tree → Prop
  | 0, _, _, _ => True
  | 1, as, bs, q => ∃ qU e r', q = .fork (.fork qU e) r' ∧ gprIso (as.getD 0 .leaf) (bs.getD 0 .leaf) e
  | 2, _, _, _ => True
  | _, _, _, _ => False

/-- Paths: isomorphisms in `U`; in `El`, from `x` to its canonical image;
trivial in `B`. -/
def gprFamPa : Nat → List Tree → List Tree → Tree → Tree → Tree → Tree → Prop
  | 0, _, _, _, x, y, e => gprIso x y e
  | 1, as, bs, _, x, y, _ =>
      gprCode (bs.getD 0 .leaf) ∧ gprEl (as.getD 0 .leaf) x ∧ y = gprCan (bs.getD 0 .leaf) x
  | 2, _, _, _, x, y, _ => x = y ∧ (x = tt ∨ x = ff)
  | _, _, _, _, _, _, _ => False

/-- From a path `w = fork q p` of `El`, the isomorphism of codes inside `q`. -/
def gprElIsoT : Tree := compT sndT (compT fstT fstT)

/-- The transports. For `El`: apply the forward program of the isomorphism. -/
def gprLiftR : Nat → Tree
  | 0 => pairT sndT (gprK gprIdIso)
  | 1 => pairT (RObj.apT (compT fstT (compT sndT (compT fstT fstT))) sndT) (gprK .leaf)
  | _ => pairT sndT (gprK .leaf)

/-- Inverse paths. -/
def gprSymR : Nat → Tree
  | 0 => pairT fstT (compT gprIsoSwapT sndT)
  | 1 => pairT (pairT (pairT (gprK .leaf) (compT gprIsoSwapT gprElIsoT)) (gprK .leaf)) (gprK .leaf)
  | _ => idT

/-- Composite paths. -/
def gprTransR : Nat → Tree
  | 0 => pairT (gprK .leaf) (compT gprIsoCompT (pairT (compT sndT fstT) (compT sndT sndT)))
  | 1 => pairT (pairT (pairT (gprK .leaf)
      (compT gprIsoCompT (pairT (compT gprElIsoT fstT) (compT gprElIsoT sndT)))) (gprK .leaf))
      (gprK .leaf)
  | _ => fstT

/-- The path of the codes `bool` (or `bool'`) to itself, as a path of
arguments of `El`, and the path of an element of `El bool` to itself. -/
def gprElId : Tree := .fork (.fork (.fork .leaf gprIdIso) .leaf) .leaf

/-- The realizers of the declarations. -/
def gprDeclR : Nat → Tree
  | 3 => gprK (.fork .leaf gprIdIso)
  | 4 => gprK (.fork .leaf gprIdIso)
  | 5 => gprK gprElId
  | 6 => gprK gprElId
  | 7 => gprK gprElId
  | 8 => gprK gprElId
  | 11 => pairT (pairT (pairT (gprK .leaf) (compT sndT fstT)) (gprK .leaf)) (gprK .leaf)
  | 12 => grProjT 1
  | _ => gprK (.fork .leaf .leaf)

/-- **The fibred realized model of the theory of families.** -/
def gprModel : GprModel where
  rel := gprFamRel
  op := gprFamOp
  Ar := gprFamAr
  Pa := gprFamPa
  liftR := gprLiftR
  symR := gprSymR
  transR := gprTransR
  argR := fun _ => idT
  declR := gprDeclR

@[simp] theorem gprModel_rel : gprModel.rel = gprFamRel := rfl
@[simp] theorem gprModel_op : gprModel.op = gprFamOp := rfl
@[simp] theorem gprModel_Ar : gprModel.Ar = gprFamAr := rfl
@[simp] theorem gprModel_Pa : gprModel.Pa = gprFamPa := rfl

/-! ### Paths, unfolded -/

theorem gprHP0 {as bs : List Tree} {x y w : Tree} :
    gprModel.HP 0 as bs x y w ↔ ∃ q e, w = .fork q e ∧ gprIso x y e := by
  unfold GprModel.HP
  simp only [gprModel_Ar, gprModel_Pa, gprFamAr, gprFamPa, true_and]

theorem gprHP1 {as bs : List Tree} {x y w : Tree} :
    gprModel.HP 1 as bs x y w ↔ ∃ qU e r' p, w = .fork (.fork (.fork qU e) r') p ∧
      gprIso (as.getD 0 .leaf) (bs.getD 0 .leaf) e ∧ gprEl (as.getD 0 .leaf) x ∧
      y = gprCan (bs.getD 0 .leaf) x := by
  unfold GprModel.HP
  simp only [gprModel_Ar, gprModel_Pa, gprFamAr, gprFamPa]
  constructor
  · rintro ⟨q, p, rfl, ⟨qU, e, r', rfl, he⟩, -, hx, rfl⟩
    exact ⟨qU, e, r', p, rfl, he, hx, rfl⟩
  · rintro ⟨qU, e, r', p, rfl, he, hx, rfl⟩
    exact ⟨_, p, rfl, ⟨qU, e, r', rfl, he⟩, he.2.1, hx, rfl⟩

theorem gprHP2 {as bs : List Tree} {x y w : Tree} :
    gprModel.HP 2 as bs x y w ↔ ∃ q p, w = .fork q p ∧ x = y ∧ (x = tt ∨ x = ff) := by
  unfold GprModel.HP
  simp only [gprModel_Ar, gprModel_Pa, gprFamAr, gprFamPa, true_and]

theorem gprHP_none {n : Nat} {as bs : List Tree} {x y w : Tree} :
    ¬ gprModel.HP (n + 3) as bs x y w := by
  rintro ⟨q, p, -, hq, -⟩
  exact (hq : False)

/-! ### The judgemental layer -/

theorem gprSrel_iff {A : Srt} {ρ : List Tree} {x y : Tree} :
    gprModel.base.srel A ρ x y ↔ x = y ∧ gprMem A.sym (gprModel.base.evL ρ A.args) x := Iff.rfl

theorem gprArgsRel_eq {η : List Tree} : ∀ {Δ : Ctx} {xs ys : List Tree},
    gprModel.base.argsRel Δ η xs ys → xs = ys
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    rw [Model.argsRel_cons_cons] at h
    have h1 := (gprSrel_iff.1 h.1).1
    rw [h1, gprArgsRel_eq h.2]
  | [], _ :: _, [], h => by simp [Model.argsRel] at h
  | [], _ :: _, _ :: _, h => by simp [Model.argsRel] at h
  | [], [], _ :: _, h => by simp [Model.argsRel] at h
  | _ :: _, [], [], h => by simp [Model.argsRel] at h
  | _ :: _, [], _ :: _, h => by simp [Model.argsRel] at h
  | _ :: _, _ :: _, [], h => by simp [Model.argsRel] at h

theorem gprArgsRel_mem {η : List Tree} {Δ : Ctx} {xs ys : List Tree} {i : Nat} {A : Srt}
    (h : gprModel.base.argsRel Δ η xs ys) (hA : Δ[i]? = some A) :
    gprMem A.sym (gprModel.base.evL η A.args) (xs.getD i default) :=
  (gprSrel_iff.1 (Model.argsRel_get gprModel.base h hA)).2

theorem gprBase_sort (k : Nat) (Δ : Ctx) : gprModel.base.DeclHolds k (.sort Δ) := by
  intro ρ ρ' h x y
  rw [gprArgsRel_eq h]

theorem gprBase_const (k : Nat) (B : Srt)
    (h : ∀ ρ, gprMem B.sym (gprModel.base.evL ρ B.args) (gprFamOp k ρ)) :
    gprModel.base.DeclHolds k (.op [] B) := by
  intro ρ ρ' hρ
  rw [← gprArgsRel_eq hρ, gprSrel_iff]
  exact ⟨rfl, h ρ⟩

theorem gprBase_neg : gprModel.base.DeclHolds 11 (.op gprCtxUX gprElV0) := by
  intro ρ ρ' h
  have hx := gprArgsRel_mem (i := 1) (A := gprElV0) h rfl
  rw [← gprArgsRel_eq h, gprSrel_iff]
  refine ⟨rfl, ?_⟩
  simp only [gprElV0, gprMem, Model.evL_cons, Model.evL_nil, Model.ev_var, List.getD_cons_zero]
    at hx ⊢
  exact gprNeg_mem hx

theorem gprBase_negneg : gprModel.base.DeclHolds 12
    (.ax gprCtxUX (.op 11 [.var 0, .op 11 [.var 0, .var 1]]) (.var 1) gprElV0) := by
  intro ρ h
  have hx := gprArgsRel_mem (i := 1) (A := gprElV0) h rfl
  simp only [gprElV0, gprMem, Model.evL_cons, Model.evL_nil, Model.ev_var, List.getD_cons_zero]
    at hx
  rw [gprSrel_iff]
  simp only [gprElV0, gprMem, Model.evL_cons, Model.evL_nil, Model.ev_var, Model.ev_op,
    List.getD_cons_zero, List.getD_cons_succ, GprModel.base_op, gprModel_op, gprFamOp]
  rw [gprNeg_neg hx]
  exact ⟨rfl, hx⟩

theorem gprBase_eq : gprModel.base.DeclHolds 13 (.op gprCtxUXY gprB) := by
  intro ρ ρ' h
  rw [← gprArgsRel_eq h, gprSrel_iff]
  refine ⟨rfl, ?_⟩
  simp only [gprB, gprMem, GprModel.base_op, gprModel_op, gprFamOp]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gprBase_eqxx : gprModel.base.DeclHolds 14
    (.ax gprCtxUX (.op 13 [.var 0, .var 1, .var 1]) (.op 9 []) gprB) := by
  intro ρ _
  rw [gprSrel_iff]
  simp [gprB, gprMem, gprFamOp]

/-- The judgemental layer is a model of the theory. -/
theorem gprBase_isModel : gprModel.base.IsModel gprFam where
  symm := by
    intro S as x y h
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, h⟩
  trans := by
    intro S as x y z h1 h2
    obtain ⟨rfl, -⟩ := h1
    exact h2
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [gprFam] at hk <;> subst hk
    · exact gprBase_sort _ _
    · exact gprBase_sort _ _
    · exact gprBase_sort _ _
    · exact gprBase_const 3 _ fun ρ => by simp [gprU, gprMem, gprFamOp, gprCode]
    · exact gprBase_const 4 _ fun ρ => by simp [gprU, gprMem, gprFamOp, gprCode]
    · exact gprBase_const 5 _ fun ρ => by simp [gprMem, gprFamOp, gprEl]
    · exact gprBase_const 6 _ fun ρ => by simp [gprMem, gprFamOp, gprEl]
    · exact gprBase_const 7 _ fun ρ => by simp [gprMem, gprFamOp, gprEl]
    · exact gprBase_const 8 _ fun ρ => by simp [gprMem, gprFamOp, gprEl]
    · exact gprBase_const 9 _ fun ρ => by simp [gprB, gprMem, gprFamOp]
    · exact gprBase_const 10 _ fun ρ => by simp [gprB, gprMem, gprFamOp]
    · exact gprBase_neg
    · exact gprBase_negneg
    · exact gprBase_eq
    · exact gprBase_eqxx

/-! ### The path layer -/

theorem gprModel_mem : ∀ S as bs q x y p, gprModel.Pa S as bs q x y p →
    gprModel.rel S as x x ∧ gprModel.rel S bs y y := by
  intro S as bs q x y p h
  match S, h with
  | 0, h =>
    simp only [gprModel_Pa, gprFamPa] at h
    exact ⟨⟨rfl, h.1⟩, ⟨rfl, h.2.1⟩⟩
  | 1, h =>
    simp only [gprModel_Pa, gprFamPa] at h
    obtain ⟨hc, hx, rfl⟩ := h
    exact ⟨⟨rfl, hx⟩, ⟨rfl, gprEl_can hc x⟩⟩
  | 2, h =>
    simp only [gprModel_Pa, gprFamPa] at h
    obtain ⟨rfl, hb⟩ := h
    exact ⟨⟨rfl, hb⟩, ⟨rfl, hb⟩⟩
  | n + 3, h => exact (h : False).elim

theorem gprModel_symm : ∀ S as bs x y w, gprModel.HP S as bs x y w →
    ∃ w', Eval (gprModel.symR S) w w' ∧ gprModel.HP S bs as y x w' := by
  intro S as bs x y w h
  match S, h with
  | 0, h =>
    obtain ⟨q, e, rfl, he⟩ := gprHP0.1 h
    obtain ⟨e', he', hiso⟩ := gprIso_symm he
    refine ⟨.fork q e', ?_, gprHP0.2 ⟨q, e', rfl, hiso⟩⟩
    show Eval (pairT fstT (compT gprIsoSwapT sndT)) _ _
    exact pairT_eval (fstT_eval _ _) (compT_eval (sndT_eval _ _) he')
  | 1, h =>
    obtain ⟨qU, e, r', p, rfl, he, hx, rfl⟩ := gprHP1.1 h
    obtain ⟨e', he', hiso⟩ := gprIso_symm he
    refine ⟨.fork (.fork (.fork .leaf e') .leaf) .leaf, ?_, gprHP1.2 ⟨_, e', _, _, rfl, hiso,
      gprEl_can he.2.1 x, ((gprCan_can he.2.1 _ x).trans (gprCan_self hx)).symm⟩⟩
    show Eval (pairT (pairT (pairT (gprK .leaf) (compT gprIsoSwapT gprElIsoT)) (gprK .leaf))
      (gprK .leaf)) _ _
    exact pairT_eval (pairT_eval (pairT_eval (gprK_eval _ _)
      (compT_eval (compT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _)) (sndT_eval _ _)) he'))
      (gprK_eval _ _)) (gprK_eval _ _)
  | 2, h =>
    obtain ⟨q, p, rfl, rfl, hx⟩ := gprHP2.1 h
    exact ⟨_, idT_eval _, gprHP2.2 ⟨q, p, rfl, rfl, hx⟩⟩
  | n + 3, h => exact absurd h gprHP_none

theorem gprModel_trans : ∀ S as bs cs x y z w w', gprModel.HP S as bs x y w →
    gprModel.HP S bs cs y z w' →
    ∃ w'', Eval (gprModel.transR S) (.fork w w') w'' ∧ gprModel.HP S as cs x z w'' := by
  intro S as bs cs x y z w w' h1 h2
  match S, h1, h2 with
  | 0, h1, h2 =>
    obtain ⟨q₁, e₁, rfl, he₁⟩ := gprHP0.1 h1
    obtain ⟨q₂, e₂, rfl, he₂⟩ := gprHP0.1 h2
    obtain ⟨e, he, hiso⟩ := gprIso_comp he₁ he₂
    refine ⟨.fork .leaf e, ?_, gprHP0.2 ⟨_, e, rfl, hiso⟩⟩
    show Eval (pairT (gprK .leaf) (compT gprIsoCompT (pairT (compT sndT fstT) (compT sndT sndT))))
      _ _
    exact pairT_eval (gprK_eval _ _) (compT_eval (pairT_eval
      (compT_eval (fstT_eval _ _) (sndT_eval _ _)) (compT_eval (sndT_eval _ _) (sndT_eval _ _))) he)
  | 1, h1, h2 =>
    obtain ⟨qU₁, e₁, r₁, p₁, rfl, he₁, hx, rfl⟩ := gprHP1.1 h1
    obtain ⟨qU₂, e₂, r₂, p₂, rfl, he₂, -, rfl⟩ := gprHP1.1 h2
    obtain ⟨e, he, hiso⟩ := gprIso_comp he₁ he₂
    refine ⟨.fork (.fork (.fork .leaf e) .leaf) .leaf, ?_, gprHP1.2 ⟨_, e, _, _, rfl, hiso, hx,
      gprCan_can he₁.2.1 _ x⟩⟩
    show Eval (pairT (pairT (pairT (gprK .leaf)
      (compT gprIsoCompT (pairT (compT gprElIsoT fstT) (compT gprElIsoT sndT)))) (gprK .leaf))
      (gprK .leaf)) _ _
    have hE : ∀ qU e r' p, Eval gprElIsoT (.fork (.fork (.fork qU e) r') p) e := fun _ _ _ _ =>
      compT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _)) (sndT_eval _ _)
    exact pairT_eval (pairT_eval (pairT_eval (gprK_eval _ _)
      (compT_eval (pairT_eval (compT_eval (fstT_eval _ _) (hE _ _ _ _))
        (compT_eval (sndT_eval _ _) (hE _ _ _ _))) he)) (gprK_eval _ _)) (gprK_eval _ _)
  | 2, h1, h2 =>
    obtain ⟨q, p, rfl, rfl, hx⟩ := gprHP2.1 h1
    obtain ⟨q', p', rfl, rfl, -⟩ := gprHP2.1 h2
    exact ⟨_, fstT_eval _ _, gprHP2.2 ⟨q, p, rfl, rfl, hx⟩⟩
  | n + 3, h1, _ => exact absurd h1 gprHP_none

/-! ### The declarations -/

/-- Destructuring a path of environments of `a : U, x : El a`. -/
theorem gprEnvUX {η η' : List Tree} {r : Tree} (h : gprModel.envP gprCtxUX η η' η η' r) :
    ∃ c x c' x' qU e a r'', η = [c, x] ∧ η' = [c', x'] ∧ r = .fork (.fork qU e) (.fork a r'') ∧
      gprIso c c' e ∧ gprModel.HP 1 [c] [c'] x x' a := by
  simp only [gprCtxUX] at h
  rw [GprModel.envP_cons] at h
  obtain ⟨c, ξ1, c', ζ1, a0, r1, rfl, rfl, rfl, h0, h⟩ := h
  rw [GprModel.envP_cons] at h
  obtain ⟨x, ξ2, x', ζ2, a1, r2, rfl, rfl, rfl, h1, h⟩ := h
  rw [GprModel.envP_nil] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨qU, e, rfl, he⟩ := gprHP0.1 h0
  refine ⟨c, x, c', x', qU, e, a1, r2, rfl, rfl, rfl, he, ?_⟩
  simpa [GprModel.sP, gprElV0] using h1

/-- Destructuring a path of environments of `a : U, x : El a, y : El a`. -/
theorem gprEnvUXY {η η' : List Tree} {r : Tree} (h : gprModel.envP gprCtxUXY η η' η η' r) :
    ∃ c x y c' x' y', η = [c, x, y] ∧ η' = [c', x', y'] ∧
      (∃ a, gprModel.HP 1 [c] [c'] x x' a) ∧ (∃ b, gprModel.HP 1 [c] [c'] y y' b) := by
  simp only [gprCtxUXY] at h
  rw [GprModel.envP_cons] at h
  obtain ⟨c, ξ1, c', ζ1, a0, r1, rfl, rfl, rfl, -, h⟩ := h
  rw [GprModel.envP_cons] at h
  obtain ⟨x, ξ2, x', ζ2, a1, r2, rfl, rfl, rfl, h1, h⟩ := h
  rw [GprModel.envP_cons] at h
  obtain ⟨y, ξ3, y', ζ3, a2, r3, rfl, rfl, rfl, h2, h⟩ := h
  rw [GprModel.envP_nil] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨c, x, y, c', x', y', rfl, rfl, ⟨a1, by simpa [GprModel.sP, gprElV0] using h1⟩,
    ⟨a2, by simpa [GprModel.sP, gprElV0] using h2⟩⟩

theorem gprDecl_sort (k : Nat) (Δ : Ctx) (hk : k = 0 ∨ k = 2) (hΔ : Δ = []) :
    gprModel.DeclF k (.sort Δ) := by
  subst hΔ
  refine ⟨?_, ?_, ?_⟩
  · intro η η' r _
    refine ⟨r, idT_eval r, ?_⟩
    rcases hk with rfl | rfl
    · exact True.intro
    · exact True.intro
  · intro as bs q x _ hx
    rcases hk with rfl | rfl
    · refine ⟨x, gprIdIso, pairT_eval (sndT_eval _ _) (gprK_eval _ _), ?_⟩
      exact gprIso_id hx.2
    · refine ⟨x, .leaf, pairT_eval (sndT_eval _ _) (gprK_eval _ _), ?_⟩
      exact ⟨rfl, hx.2⟩
  · intro as as' bs bs' h1 h2 x y w
    rw [gprArgsRel_eq h1, gprArgsRel_eq h2]

theorem gprDecl_El : gprModel.DeclF 1 (.sort [gprU]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η η' r h
    rw [GprModel.envP_cons] at h
    obtain ⟨c, ξ1, c', ζ1, a0, r1, rfl, rfl, rfl, h0, h⟩ := h
    rw [GprModel.envP_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨qU, e, rfl, he⟩ := gprHP0.1 h0
    exact ⟨_, idT_eval _, qU, e, r1, rfl, he⟩
  · intro as bs q x hq hx
    obtain ⟨qU, e, r', rfl, he⟩ := hq
    obtain ⟨hc, hc', f, g, rfl, hf, -⟩ := he
    refine ⟨gprCan (bs.getD 0 .leaf) x, .leaf, ?_, hc', hx.2, rfl⟩
    exact pairT_eval (RObj.apT_eval (compT_eval (compT_eval (compT_eval (fstT_eval _ _)
      (fstT_eval _ _)) (sndT_eval _ _)) (fstT_eval _ _)) (sndT_eval _ _) (hf x hx.2))
      (gprK_eval _ _)
  · intro as as' bs bs' h1 h2 x y w
    rw [gprArgsRel_eq h1, gprArgsRel_eq h2]

/-- A constant operation into `U`. -/
theorem gprDecl_code (k : Nat) (c : Tree) (hc : gprCode c) (hop : gprFamOp k [] = c)
    (hR : gprDeclR k = gprK (.fork .leaf gprIdIso)) : gprModel.DeclF k (.op [] gprU) := by
  intro η η' ζ r _ hr
  rw [GprModel.envP_nil] at hr
  obtain ⟨rfl, rfl⟩ := hr
  refine ⟨_, ?_, gprHP0.2 ⟨.leaf, gprIdIso, rfl, ?_⟩⟩
  · show Eval (gprDeclR k) r _
    rw [hR]
    exact gprK_eval _ _
  · simp only [gprModel_op, hop]
    exact gprIso_id hc

/-- A constant operation into `El c`. -/
theorem gprDecl_elem (k j : Nat) (c x : Tree) (hj : gprFamOp j [] = c) (hx : gprEl c x)
    (hop : gprFamOp k [] = x) (hR : gprDeclR k = gprK gprElId) :
    gprModel.DeclF k (.op [] ⟨1, [.op j []]⟩) := by
  intro η η' ζ r _ hr
  rw [GprModel.envP_nil] at hr
  obtain ⟨rfl, rfl⟩ := hr
  refine ⟨gprElId, ?_, ?_⟩
  · show Eval (gprDeclR k) r _
    rw [hR]
    exact gprK_eval _ _
  · simp only [GprModel.sP, Model.evL_cons, Model.evL_nil, Model.ev_op, GprModel.base_op,
      gprModel_op, hj, hop]
    refine gprHP1.2 ⟨.leaf, gprIdIso, .leaf, .leaf, rfl, ?_, ?_, ?_⟩
    · exact gprIso_id (gprEl_code hx)
    · simpa using hx
    · simpa using (gprCan_self hx).symm

/-- A constant operation into `B`. -/
theorem gprDecl_bool (k : Nat) (b : Tree) (hb : b = tt ∨ b = ff) (hop : gprFamOp k [] = b)
    (hR : gprDeclR k = gprK (.fork .leaf .leaf)) : gprModel.DeclF k (.op [] gprB) := by
  intro η η' ζ r _ hr
  rw [GprModel.envP_nil] at hr
  obtain ⟨rfl, rfl⟩ := hr
  refine ⟨_, ?_, gprHP2.2 ⟨.leaf, .leaf, rfl, rfl, ?_⟩⟩
  · show Eval (gprDeclR k) r _
    rw [hR]
    exact gprK_eval _ _
  · simpa [hop] using hb

theorem gprDecl_neg : gprModel.DeclF 11 (.op gprCtxUX gprElV0) := by
  intro η η' ζ r hrel hr
  have hζ := gprArgsRel_eq hrel
  subst hζ
  obtain ⟨c, x, c', x', qU, e, a, r'', rfl, rfl, rfl, he, h1⟩ := gprEnvUX hr
  obtain ⟨-, -, -, -, -, -, hx, rfl⟩ := gprHP1.1 h1
  simp only [List.getD_cons_zero] at hx
  refine ⟨.fork (.fork (.fork .leaf e) .leaf) .leaf, ?_, ?_⟩
  · show Eval (pairT (pairT (pairT (gprK .leaf) (compT sndT fstT)) (gprK .leaf)) (gprK .leaf)) _ _
    exact pairT_eval (pairT_eval (pairT_eval (gprK_eval _ _)
      (compT_eval (fstT_eval _ _) (sndT_eval _ _))) (gprK_eval _ _)) (gprK_eval _ _)
  · simp only [GprModel.sP, gprElV0, Model.evL_cons, Model.evL_nil, Model.ev_var,
      List.getD_cons_zero, gprModel_op, gprFamOp, List.getD_cons_succ]
    refine gprHP1.2 ⟨.leaf, e, .leaf, .leaf, rfl, by simpa using he, by simpa using gprNeg_mem hx, ?_⟩
    simpa using gprNeg_can hx he.2.1

theorem gprDecl_negneg :
    gprModel.DeclF 12 (.ax gprCtxUX (.op 11 [.var 0, .op 11 [.var 0, .var 1]]) (.var 1) gprElV0) := by
  intro η η' e hr
  obtain ⟨c, x, c', x', qU, e', a, r'', rfl, rfl, rfl, he, h1⟩ := gprEnvUX hr
  obtain ⟨-, -, -, -, -, -, hx, -⟩ := gprHP1.1 h1
  simp only [List.getD_cons_zero] at hx
  refine ⟨a, ?_, ?_⟩
  · show Eval (grProjT 1) _ _
    exact compT_eval (sndT_eval _ _) (fstT_eval _ _)
  · simp only [GprModel.sP, gprElV0, Model.evL_cons, Model.evL_nil, Model.ev_var, Model.ev_op,
      List.getD_cons_zero, List.getD_cons_succ, GprModel.base_op, gprModel_op, gprFamOp]
    rw [gprNeg_neg hx]
    exact h1

theorem gprDecl_eq : gprModel.DeclF 13 (.op gprCtxUXY gprB) := by
  intro η η' ζ r hrel hr
  have hζ := gprArgsRel_eq hrel
  subst hζ
  obtain ⟨c, x, y, c', x', y', rfl, rfl, ⟨a, ha⟩, ⟨b, hb⟩⟩ := gprEnvUXY hr
  obtain ⟨-, e, -, -, -, he, hx, rfl⟩ := gprHP1.1 ha
  obtain ⟨-, -, -, -, -, -, hy, rfl⟩ := gprHP1.1 hb
  simp only [List.getD_cons_zero] at he hx hy
  refine ⟨.fork .leaf .leaf, gprK_eval _ _, gprHP2.2 ⟨.leaf, .leaf, rfl, ?_, ?_⟩⟩
  · simp only [gprModel_op, gprFamOp, List.getD_cons_succ, List.getD_cons_zero]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have : gprCan c' x ≠ gprCan c' y := fun h => hxy (gprCan_inj hx hy he.2.1 h)
      simp [hxy, this]
  · simp only [gprModel_op, gprFamOp, List.getD_cons_succ, List.getD_cons_zero]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem gprDecl_eqxx :
    gprModel.DeclF 14 (.ax gprCtxUX (.op 13 [.var 0, .var 1, .var 1]) (.op 9 []) gprB) := by
  intro η η' e _
  refine ⟨.fork .leaf .leaf, gprK_eval _ _, gprHP2.2 ⟨.leaf, .leaf, rfl, ?_, Or.inl ?_⟩⟩
  · simp [gprFamOp]
  · simp [gprFamOp]

/-- **The theory of families has a fibred realized model** in which `bool`
and `bool'` are joined by a path of `U` and the transport of `El` moves the
elements. -/
theorem gprModel_isFModel : gprModel.IsFModel gprFam where
  base := gprBase_isModel
  mem := gprModel_mem
  symm := gprModel_symm
  trans := gprModel_trans
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [gprFam] at hk <;> subst hk
    · exact gprDecl_sort 0 [] (Or.inl rfl) rfl
    · exact gprDecl_El
    · exact gprDecl_sort 2 [] (Or.inr rfl) rfl
    · exact gprDecl_code 3 _ (Or.inl rfl) rfl rfl
    · exact gprDecl_code 4 _ (Or.inr rfl) rfl rfl
    · exact gprDecl_elem 5 3 gprCodeB tt rfl (Or.inl ⟨rfl, Or.inl rfl⟩) rfl rfl
    · exact gprDecl_elem 6 3 gprCodeB ff rfl (Or.inl ⟨rfl, Or.inr rfl⟩) rfl rfl
    · exact gprDecl_elem 7 4 gprCodeT (gprTag tt) rfl (Or.inr ⟨rfl, Or.inl rfl⟩) rfl rfl
    · exact gprDecl_elem 8 4 gprCodeT (gprTag ff) rfl (Or.inr ⟨rfl, Or.inr rfl⟩) rfl rfl
    · exact gprDecl_bool 9 tt (Or.inl rfl) rfl rfl
    · exact gprDecl_bool 10 ff (Or.inr rfl) rfl rfl
    · exact gprDecl_neg
    · exact gprDecl_negneg
    · exact gprDecl_eq
    · exact gprDecl_eqxx

/-! ## Transport moves elements -/

/-- The path of arguments of `El` from `[bool]` to `[bool']` over `gprTagIso`. -/
def gprQTag : Tree := .fork (.fork .leaf gprTagIso) .leaf

theorem gprQTag_ar : gprModel.Ar 1 [gprCodeB] [gprCodeT] gprQTag :=
  ⟨.leaf, gprTagIso, .leaf, rfl, gprIso_tag⟩

/-- **The transport of `El` along `bool ⇝ bool'` moves `tt` to `tt'`**: the
transport program applied to the path of codes and to `tt ∈ El bool` returns
`△ △ tt ∈ El bool'` and a path over the path of codes. -/
theorem gprLift_moves : Eval (gprModel.liftR 1) (.fork gprQTag tt) (.fork (gprTag tt) .leaf) ∧
    gprModel.Pa 1 [gprCodeB] [gprCodeT] gprQTag tt (gprTag tt) .leaf ∧ tt ≠ gprTag tt := by
  refine ⟨?_, ⟨Or.inr rfl, Or.inl ⟨rfl, Or.inl rfl⟩, by decide⟩, by decide⟩
  show Eval (gprLiftR 1) _ _
  exact pairT_eval (RObj.apT_eval (compT_eval (compT_eval (compT_eval (fstT_eval _ _)
    (fstT_eval _ _)) (sndT_eval _ _)) (fstT_eval _ _)) (sndT_eval _ _)
    (pairT_eval (gprK_eval _ _) (idT_eval _))) (gprK_eval _ _)

/-- The same transport, run by the kernel with the fuel-bounded evaluator. -/
theorem gprLift_kernel :
    Tree.ap 1000 (gprLiftR 1) (.fork gprQTag ff) = some (.fork (gprTag ff) .leaf) := by
  decide +kernel

/-! ## What soundness gives -/

/-- **Terms into `B` are invariant along paths.** For every accepted derivation
of `Γ ⊢ t : B` and every path of environments `ρ ⇝ ρ'`, `t` has the same value
at both ends. -/
theorem gprFam_invariant {Γ : Ctx} {t : Tm} {d : Deriv} (h : check gprFam (.tm Γ t gprB) d = true)
    {ρ ρ' : List Tree} {r : Tree} (hr : gprModel.envP Γ ρ ρ' ρ ρ' r) :
    gprModel.base.ev ρ t = gprModel.base.ev ρ' t := by
  obtain ⟨w, -, hw⟩ := GprModel.realize_sound gprFam_scoped gprModel_isFModel d h ρ ρ' r hr
  obtain ⟨-, -, -, he, -⟩ := gprHP2.1 hw
  exact he

/-- The path of environments of `a : U, x : El a` from `(bool, x)` to
`(bool', tag x)`: the path `gprTagIso` of codes, and the path of `x` over it. -/
def gprRPath : Tree := .fork (.fork .leaf gprTagIso) (.fork (.fork gprQTag .leaf) .leaf)

theorem gprRPath_envP {x : Tree} (hx : x = tt ∨ x = ff) :
    gprModel.envP gprCtxUX [gprCodeB, x] [gprCodeT, gprTag x] [gprCodeB, x] [gprCodeT, gprTag x]
      gprRPath := by
  simp only [gprCtxUX, gprRPath]
  rw [GprModel.envP_cons_cons, GprModel.envP_cons_cons, GprModel.envP_nil]
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact gprHP0.2 ⟨.leaf, gprTagIso, rfl, gprIso_tag⟩
  · simp only [GprModel.sP, gprElV0, Model.evL_cons, Model.evL_nil, Model.ev_var,
      List.getD_cons_zero]
    refine gprHP1.2 ⟨.leaf, gprTagIso, .leaf, .leaf, rfl, gprIso_tag, ?_, ?_⟩
    · exact Or.inl ⟨rfl, hx⟩
    · rcases hx with rfl | rfl <;> decide

/-- **No term tells `bool` from `bool'`.** For every derivable
`a : U, x : El a ⊢ t : B`, the value of `t` at `(bool, x)` is its value at
`(bool', tag x)`, for `x` either boolean; yet `bool ≠ bool'` (`gprCodeB_ne`). -/
theorem gprFam_bool_iso {t : Tm} {d : Deriv} (h : check gprFam (.tm gprCtxUX t gprB) d = true)
    {x : Tree} (hx : x = tt ∨ x = ff) :
    gprModel.base.ev [gprCodeB, x] t = gprModel.base.ev [gprCodeT, gprTag x] t :=
  gprFam_invariant h (gprRPath_envP hx)

/-- The judgement `a : U, x : El a ⊢ neg a x : El a`. -/
def gprNegJ : Judgement := .tm gprCtxUX (.op 11 [.var 0, .var 1]) gprElV0

/-- Its derivation. -/
def gprNegD : Deriv :=
  .op (.argsCons (.var gprDCtxUX) (.argsCons (.var gprDCtxUX) (.argsNil gprDCtxUX)))

theorem gprNeg_check : check gprFam gprNegJ gprNegD = true := by decide +kernel

/-- **The extracted realizer, run.** The realizer of the derivation of
`a : U, x : El a ⊢ neg a x : El a`, run by the kernel on the path
`(bool, tt) ⇝ (bool', tt')`, returns a path over `gprTagIso`. By soundness it
joins `neg bool tt = ff` to `neg bool' tt' = ff'` (`gprNeg_realizer_path`). -/
theorem gprNeg_realizer_kernel :
    Tree.ap 1000 (gprModel.realize gprFam gprNegJ gprNegD) gprRPath =
      some (.fork (.fork (.fork .leaf gprTagIso) .leaf) .leaf) := by
  decide +kernel

theorem gprNeg_realizer_path :
    gprModel.HP 1 [gprCodeB] [gprCodeT] ff (gprTag ff)
      (.fork (.fork (.fork .leaf gprTagIso) .leaf) .leaf) := by
  obtain ⟨w, hw, hW⟩ := GprModel.realize_sound gprFam_scoped gprModel_isFModel gprNegD
    gprNeg_check _ _ _ (gprRPath_envP (x := tt) (Or.inl rfl))
  have e := hw.det (ap_sound _ _ _ _ gprNeg_realizer_kernel)
  subst e
  have h1 : gprModel.base.ev [gprCodeB, tt] (.op 11 [.var 0, .var 1]) = ff := by
    simp [gprFamOp] <;> decide
  have h2 : gprModel.base.ev [gprCodeT, gprTag tt] (.op 11 [.var 0, .var 1]) = gprTag ff := by
    simp [gprFamOp] <;> decide
  rw [h1, h2] at hW
  simpa [GprModel.sP, gprElV0] using hW

/-! ## The fibred conditions have content -/

/-- The model with an extra operation `isBool : U → B` (symbol 15), `yes` at
`bool` and `no` elsewhere, and the tree `e` as its realizer. -/
def gprIsBoolModel (e : Tree) : GprModel :=
  { gprModel with
    op := fun k as => if k = 15 then (if as.getD 0 .leaf = gprCodeB then tt else ff)
      else gprFamOp k as
    declR := fun k => if k = 15 then e else gprDeclR k }

/-- **`isBool` is not realized.** Whatever tree `e` is chosen as its
realizer, the fibred condition of an operation `isBool : U → B` that is `yes`
at `bool` and `no` at `bool'` fails, in the model with the same paths: along
the path `bool ⇝ bool'` it would need a path from `yes` to `no` in `B`.
(Judgementally, `isBool` is a fine operation: it sends codes to booleans.) -/
theorem gprIsBool_not_realized (e : Tree) :
    ¬ (gprIsBoolModel e).DeclF 15 (.op [gprU] gprB) := by
  intro h
  have hr : (gprIsBoolModel e).envP [gprU] [gprCodeB] [gprCodeT] [gprCodeB] [gprCodeT]
      (.fork (.fork .leaf gprTagIso) .leaf) := by
    rw [GprModel.envP_cons_cons, GprModel.envP_nil]
    exact ⟨⟨.leaf, gprTagIso, rfl, trivial, gprIso_tag⟩, rfl, rfl⟩
  have hrel : (gprIsBoolModel e).base.argsRel [gprU] [gprCodeT] [gprCodeT] [gprCodeT] := by
    rw [Model.argsRel_cons_cons]
    exact ⟨⟨rfl, Or.inr rfl⟩, by simp⟩
  obtain ⟨w, -, hw⟩ := h _ _ _ _ hrel hr
  obtain ⟨q, p, -, -, hp⟩ := hw
  simp [gprIsBoolModel, gprModel, gprFamPa, gprB, gprCodeB, gprCodeT, Tree.tt, Tree.ff] at hp

/-! ## What a PER-style realized model cannot do -/

/-- **No PER-style transport between `El bool` and `El bool'`.** In any
realized model of the theory in the sense of `GatRealSound` in which `tt` is an
element of `El bool` but not of `El bool'`, no tree realizes `bool = bool'` in
`U`: the condition of the sort symbol `El` would transport the realizer of
`tt = tt` from `El bool` to `El bool'`, keeping `tt`. -/
theorem gprGr_no_path (G : GrModel Tree) (hG : G.IsRModel gprFam)
    (h1 : ∃ a, G.E 1 [gprCodeB] tt tt a) (h2 : ∀ b, ¬ G.E 1 [gprCodeT] tt tt b) (e : Tree) :
    ¬ G.E 0 [] gprCodeB gprCodeT e := by
  intro he
  obtain ⟨a, ha⟩ := h1
  have hd := hG.decl 1 (.sort [gprU]) rfl
  simp only [GrModel.DeclR] at hd
  have hargs : G.argsE [gprU] [gprCodeB] [gprCodeB] [gprCodeT] (.fork e .leaf) := by
    rw [GrModel.argsE_cons_cons]
    exact ⟨by simpa [GrModel.sE, gprU] using he, by simp⟩
  obtain ⟨b, -, hb⟩ := hd.1 _ _ _ hargs tt tt a ha
  exact h2 b hb

end Gat
end TreeCalculus

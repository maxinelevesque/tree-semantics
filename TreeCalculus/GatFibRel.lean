/-
# Fibred realized models and the PER-style realized models

How the fibred reading of `GatFib` relates to the earlier ones.

**Forgetting the paths between fibres** (`GprModel.toGr`). A fibred realized
model restricts to a realized model in the sense of `GatRealSound`: a tree
realizes `x = y` in `S as` when `x` and `y` are judgementally equal and the
tree is a path from `x` to `y` over a loop of the arguments `as ⇝ as`. Inverse
and composite are those of the fibred model; an operation, an axiom and a sort
axiom keep their realizers (a path of argument environments over loops is a
realizer of an environment in the PER-style sense, and conversely); a sort
symbol transports by keeping the realizer (`fork sndT sndT`), which is sound
because judgementally equal arguments give the same paths (`resp`). So
`toGr_isRModel`: **every fibred realized model of `P` gives a `GrModel` of
`P`**, and forgetting its realizers gives the PER model whose relation is the
judgemental one restricted to elements joined by a loop path (`toGr_rel`); by
`GrModel.toModel_isModel` that is a model in the sense of `GatModel`. What is
lost is every path whose endpoints are not judgementally equal, whether
between different fibres or inside one fibre: the path `bool ⇝ bool'` of
`GatFibFam` lies inside the single fibre `U`, and a `GrModel` of that theory
in which `tt` is in `El bool` but not in `El bool'` cannot carry it
(`gprGr_no_path`, under exactly those membership assumptions).

**The other direction fails for the instance.** The universe of `GatFibFam`
has a realized path between two codes that are not judgementally equal and
whose element sorts are disjoint; in its restriction `gprModel.toGr gprFam`
the realized equalities of `U` hold only between equal codes (`gprToGr_U`).

* **`GprModel.toGr`**, `GprModel.toGr_sE`, `GprModel.toGr_argsE`
* **`GprModel.toGr_isRModel`**   `M.IsFModel P → (M.toGr P).IsRModel P`
* `GprModel.toGr_rel`             what forgetting the realizers gives
* `gprToGr_isRModel`, **`gprToGr_U`**   the instance: its fibre-wise part is a `GrModel` in
                                  which `bool` and `bool'` are not related

Not proved here. That every PER model (or every `GrModel`) arises from a
fibred one with discrete paths between fibres; a map back from `GrModel` to
fibred models in general (in a `GrModel` a sort transports realizers along
realized equality of arguments keeping the elements, while a fibred model
asks paths between fibres to be over paths of arguments, and the two notions
of path of arguments differ). Models of the PER readings of `GatEvid` and
`GatPerReal` are not compared with fibred models.
-/
import TreeCalculus.GatFibFam

namespace TreeCalculus
namespace Gat

open Tree

namespace GprModel

/-- **The fibre-wise part of a fibred realized model**, a `GrModel`: `a`
realizes `x = y` in `S as` when `x`, `y` are judgementally equal and `a` is a
path from `x` to `y` over a loop of `as`. Sort symbols of `P` keep the
realizer; other declarations keep the fibred model's realizers. -/
def toGr (P : Pres) (M : GprModel) : GrModel Tree where
  E S as x y a := M.rel S as x y ∧ M.HP S as as x y a
  op := M.op
  symR := M.symR
  transR := M.transR
  declR k := match P[k]? with
    | some (.sort _) => .fork sndT sndT
    | _ => M.declR k

variable {P : Pres} {M : GprModel}

theorem toGr_evL (ρ : List Tree) (ts : List Tm) : (M.toGr P).toModel.evL ρ ts = M.base.evL ρ ts :=
  Model.grEvL_congr (M := (M.toGr P).toModel) (N := M.base) rfl ρ ts

theorem toGr_ev (ρ : List Tree) (t : Tm) : (M.toGr P).toModel.ev ρ t = M.base.ev ρ t :=
  Model.grEv_congr (M := (M.toGr P).toModel) (N := M.base) rfl ρ t

theorem toGr_sE (A : Srt) (ρ : List Tree) (x y a : Tree) :
    (M.toGr P).sE A ρ x y a ↔ M.base.srel A ρ x y ∧ M.sP A ρ ρ x y a := by
  show (M.toGr P).E A.sym ((M.toGr P).toModel.evL ρ A.args) x y a ↔ _
  rw [toGr_evL]
  exact Iff.rfl

/-- A realizer of an environment in the fibre-wise part is a path of
environments over loops, between judgementally equal environments. -/
theorem toGr_argsE {η : List Tree} : ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree},
    (M.toGr P).argsE Δ η xs ys r → M.base.argsRel Δ η xs ys ∧ M.envP Δ η η xs ys r
  | [], xs, ys, r, h => by
    rw [GrModel.argsE_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | A :: Δ, _, _, _, h => by
    rw [GrModel.argsE_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    rw [toGr_sE] at ha
    have ih := toGr_argsE h
    rw [Model.argsRel_cons_cons]
    exact ⟨⟨ha.1, ih.1⟩, (M.envP_cons_cons _ _ _ _ _ _ _ _ _ _).2 ⟨ha.2, ih.2⟩⟩

/-- **The fibre-wise part of a fibred realized model is a realized model** in
the sense of `GatRealSound`. -/
theorem toGr_isRModel (hM : M.IsFModel P) : (M.toGr P).IsRModel P where
  symm := by
    rintro S as x y a ⟨hr, hp⟩
    obtain ⟨b, hb, hB⟩ := hM.symm _ _ _ _ _ _ hp
    exact ⟨b, hb, hM.base.symm _ _ _ _ hr, hB⟩
  trans := by
    rintro S as x y z a b ⟨hr1, hp1⟩ ⟨hr2, hp2⟩
    obtain ⟨c, hc, hC⟩ := hM.trans _ _ _ _ _ _ _ _ _ hp1 hp2
    exact ⟨c, hc, hM.base.trans _ _ _ _ _ hr1 hr2, hC⟩
  decl := by
    intro k D hk
    have hF := hM.decl k D hk
    have h0 := hM.base.decl k D hk
    cases D with
    | sort Δ =>
      simp only [DeclF] at hF
      have hR : (M.toGr P).declR k = .fork sndT sndT := by simp [toGr, hk]
      simp only [GrModel.DeclR, hR, grFst_fork, grSnd_fork]
      constructor
      · rintro η η' r hr x y a ⟨hx, ha⟩
        obtain ⟨hrel, -⟩ := toGr_argsE hr
        exact ⟨a, sndT_eval _ _, (h0 η η' hrel x y).1 hx, (hF.2.2 _ _ _ _ hrel hrel x y a).1 ha⟩
      · rintro η η' r hr x y a ⟨hx, ha⟩
        obtain ⟨hrel, -⟩ := toGr_argsE hr
        exact ⟨a, sndT_eval _ _, (h0 η η' hrel x y).2 hx, (hF.2.2 _ _ _ _ hrel hrel x y a).2 ha⟩
    | op Δ B =>
      have hR : (M.toGr P).declR k = M.declR k := by simp [toGr, hk]
      intro η η' r hr
      obtain ⟨hrel, henv⟩ := toGr_argsE hr
      obtain ⟨w, hw, hW⟩ := hF η η η' r hrel henv
      refine ⟨w, by rw [hR]; exact hw, ?_⟩
      rw [toGr_sE]
      exact ⟨h0 η η' hrel, hW⟩
    | ax Δ l r A =>
      have hR : (M.toGr P).declR k = M.declR k := by simp [toGr, hk]
      intro η e he
      obtain ⟨hrel, henv⟩ := toGr_argsE he
      obtain ⟨w, hw, hW⟩ := hF η η e henv
      refine ⟨w, by rw [hR]; exact hw, ?_⟩
      rw [toGr_sE]
      simp only [toGr_ev]
      exact ⟨h0 η hrel, hW⟩
    | sortAx Δ A B =>
      simp only [DeclF] at hF
      have hR : (M.toGr P).declR k = M.declR k := by simp [toGr, hk]
      simp only [GrModel.DeclR, hR]
      constructor
      · intro η e he x y a ha
        obtain ⟨hrel, henv⟩ := toGr_argsE he
        rw [toGr_sE] at ha
        obtain ⟨b, hb, hB⟩ := hF.1 η η e henv x y a ha.2
        refine ⟨b, hb, ?_⟩
        rw [toGr_sE]
        exact ⟨(h0 η hrel x y).1 ha.1, hB⟩
      · intro η e he x y a ha
        obtain ⟨hrel, henv⟩ := toGr_argsE he
        rw [toGr_sE] at ha
        obtain ⟨b, hb, hB⟩ := hF.2 η η e henv x y a ha.2
        refine ⟨b, hb, ?_⟩
        rw [toGr_sE]
        exact ⟨(h0 η hrel x y).2 ha.1, hB⟩

/-- **Forgetting the realizers of the fibre-wise part**: two values are
related when they are judgementally equal and joined by a path over a loop of
the arguments. -/
theorem toGr_rel (S : Nat) (as : List Tree) (x y : Tree) :
    (M.toGr P).toModel.rel S as x y ↔ M.rel S as x y ∧ ∃ a, M.HP S as as x y a := by
  constructor
  · rintro ⟨a, h1, h2⟩
    exact ⟨h1, a, h2⟩
  · rintro ⟨h1, a, h2⟩
    exact ⟨a, h1, h2⟩

end GprModel

/-! ## The instance -/

theorem gprToGr_isRModel : (gprModel.toGr gprFam).IsRModel gprFam :=
  GprModel.toGr_isRModel gprModel_isFModel

/-- **The fibre-wise part forgets the path `bool ⇝ bool'`**: in it, a realized
equality of `U` holds only between equal codes, while the fibred model has the
path `gprTagIso` from `bool` to `bool'` (`gprIso_tag`). -/
theorem gprToGr_U {c c' e : Tree} (h : (gprModel.toGr gprFam).E 0 [] c c' e) : c = c' :=
  h.1.1

end Gat
end TreeCalculus

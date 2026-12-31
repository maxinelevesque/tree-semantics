/-
# The actual open-checker monotonicity induction motive

The motive quantifies over presentation and problem codes and contains the
literal checker at arbitrary open fuel. Naturality is supplied by actual
object substitution equations, including the complete recursive dispatch.

* **`gsa14MonoChk_fam`**: `Mono(chk n p x, chk (succ n) p x)` is a natural
  three-index family.
* **`gsa14MonoAll_fam`**: quantifying `p,x` gives a natural family in `n`,
  suitable for the actual dependent natural-number eliminator.

Not proved here. The base/step proof terms of this induction, its closed
uniform monotonicity theorem, or internal monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptOpenWhole
import TreeCalculus.GatSelfAcceptBoolAnd

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g A t n p x n' p' x' : Tm}

theorem gsa14IdSub_typed (hg : GinT g Con) : GinT (idS g) (Sub g g) :=
  Derivable.op (f := 4) (Δ := [Con]) (B := Sub (v 0) (v 0)) (σ := [g]) rfl
    (.argsCons hg (.argsNil .teleNil))

theorem gsa14TmId (hg : GinT g Con) (hA : GinT A (Ty g)) (ht : GinT t (TmS g A)) :
    GinE (tmSub g g A t (idS g)) t (TmS g A) :=
  Derivable.ax (k := 13) (Δ := [Con, Ty (v 0), TmS (v 0) (v 1)])
    (l := tmSub (v 0) (v 0) (v 1) (v 2) (idS (v 0))) (r := v 2)
    (A := TmS (v 0) (v 1)) (σ := [g, A, t]) rfl
    (.argsCons hg (.argsCons hA (.argsCons ht (.argsNil .teleNil))))

/-- Congruence of the entire actual applied checker in all three open inputs. -/
theorem gsa14ChkApCong (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hp : GinT p (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g)))
    (en : GinE n n' (TmS g (giNatTy g))) (ep : GinE p p' (TmS g (giNatTy g)))
    (ex : GinE x x' (TmS g (giNatTy g))) :
    GinE (gskApB g (gskChkI g n p) x) (gskApB g (gskChkI g n' p') x') (TmS g (ginBo g)) :=
  (gsa14TmId hg (ginT_bool hg) (gskT_apB hg (gskT_chk hg hn hp) hx)).symm.trans
    (gsa14OpenChkAp hg hg (gsa14IdSub_typed hg) hn hp hx
      ((gsa14TmId hg (ginT_nat hg) hn).trans en)
      ((gsa14TmId hg (ginT_nat hg) hp).trans ep)
      ((gsa14TmId hg (ginT_nat hg) hx).trans ex))

end

/-- The actual checker implication at one fuel, presentation, and problem. -/
def gsa14MonoChk (g n p x : Tm) : Tm :=
  gsa14MonoF g (gskApB g (gskChkI g n p) x) (gskApB g (gskChkI g (giSucc g n) p) x)

/-- Naturality of the literal whole-checker implication motive. -/
theorem gsa14MonoChk_fam : GsiFam3 gsa14MonoChk where
  ty := fun hg hn hp hx => gsa14MonoF_typed hg
    (gskT_apB hg (gskT_chk hg hn hp) hx)
    (gskT_apB hg (gskT_chk hg (ginT_succ hg hn) hp) hx)
  sub := fun hg hd hs hn hp hx => by
    have hA := gskT_apB hd (gskT_chk hd hn hp) hx
    have hB := gskT_apB hd (gskT_chk hd (ginT_succ hd hn) hp) hx
    have en := Derivable.refl (gslT_subN hg hd hs hn)
    have ep := Derivable.refl (gslT_subN hg hd hs hp)
    have ex := Derivable.refl (gslT_subN hg hd hs hx)
    exact (gsa14MonoF_sub hg hd hs hA hB).trans (gsa14MonoF_cong hg
      (gsa14OpenChkAp hg hd hs hn hp hx en ep ex)
      (gsa14OpenChkAp hg hd hs (ginT_succ hd hn) hp hx (ginSuccSub hg hd hn hs) ep ex))
  cong := fun hg hn hp hx en ep ex => gsa14MonoF_cong hg
    (gsa14ChkApCong hg hn hp hx en ep ex)
    (gsa14ChkApCong hg (ginT_succ hg hn) hp hx (ginCongSucc hg en) ep ex)

/-- Uniform presentation/problem quantifiers over an open fuel variable. -/
def gsa14MonoAll (g n : Tm) : Tm := gsePi (gsiPi3 gsa14MonoChk) g n

theorem gsa14MonoAll_fam : GseFam gsa14MonoAll := gsePi_fam (gsiPi3_fam gsa14MonoChk_fam)

end Gat
end TreeCalculus

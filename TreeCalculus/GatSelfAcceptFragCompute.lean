/-
# Actual all-code computation of the restricted numeric proof recognizer

The recursive proof fuel and the carried global syntax budget are distinct
numeric inputs. The latter is transported beneath the same literal three
binders as the presentation parameter of the whole checker.

* **`gsa14FragCompute`**: the actual restricted proof recognizer computes
  its specified result on every numeric input, including malformed codes,
  by derivable `giPres` equations.

Not proved here. Concrete grammar completeness or internal fragment
soundness. This computation theorem does not turn numeric truth into a
uniform internal soundness proof.
-/
import TreeCalculus.GatSelfAcceptFragSyntax

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s m n f x : Tm} {M N X : Nat}

theorem gsa14FragStepCompute (hd : GinT d Con) (hm : GinT m (TmS d (giNatTy d)))
    (hg : GinT g Con) (hs : GinT s (Sub g d))
    (em : GinE (gsa14SN g d s m) (giNum g M) (TmS g (giNatTy g)))
    (k : Nat) (hf : GinT f (TmS g (ginNB g))) (hr : gsa14BRun g f (gsa14FragValidG M k)) :
    gsa14BRun g (gsa14BSub g (ginEH d) (gsa14BAtStep g d s (giNum g k) f) (gsa14FragStep d m))
      (gsa14FragValidG M (k + 1)) := by
  intro u i hu eu
  have hK := ginT_NE (gslT_EH hd)
  have hρ := gsa14BAtStepT hg hd hs (ginT_num hg k) hf
  have hκ := gsa14BBodyAtT hg hd hs (ginT_num hg k) hf hu
  have hargs : Derivable giPres (.args [] [g, d, s, m, giNum g k, f, u]
      [g, d, s, m, giNum g k, f, u] gsa14BBodyCtx) :=
    .argsCons hg (.argsCons hd (.argsCons hs (.argsCons hm (.argsCons (ginT_num hg k)
      (.argsCons hf (.argsCons hu (.argsNil .teleNil)))))))
  have eM := (ginStepInst gsa14BUpAt_c _ hargs).trans em
  have eX := (ginStepInst gsa14BLvAt_c _ hargs).trans eu
  have eR := ginStepInst gsa14BRvAt_c _ hargs
  have eBody := (gsa14FragStep_rel (gsa14RelCompute hg hK hκ)
    (termOK := gsa14MonTOKI (ginEK d) (gskChkP d m)) (ft := fun _ => gsa14MonTOKG M)
    (r := gskApB (ginEK d) (gskChkR d)) (fr := fun _ => gsa14FragValidG M k) (fx := fun _ => i)
    (fun ha => ⟨gsa14MonTOK_typed hK (gskT_chkP hd hm) ha.1,
      gsa14MonTOKCompute hg hK hκ (gskT_chkP hd hm) ha.1 eM ha.2⟩)
    (fun ha => by
      have hAs := gslT_subN hg hK hκ ha.1
      refine ⟨gskT_apB hK (gskT_chkR hd) ha.1, ?_⟩
      exact (gslAplSubNB hg hK hκ (gskT_chkR hd) ha.1).trans
        ((gslCongApl hg eR (.refl hAs) hAs).trans (hr hAs ha.2))) ⟨gslT_EB hd, eX⟩).2
  exact (gsa14SubLamApp hg (gslT_EH hd) hρ (gsa14FragBody_typed hd hm) hu).trans eBody

/-- Every numeric input is computed by actual object equations, under arbitrary substitution. -/
theorem gsa14FragCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hm : GinT m (TmS d (giNatTy d))) (hx : GinT x (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) (giNum g N) (TmS g (giNatTy g)))
    (em : GinE (gsa14SN g d s m) (giNum g M) (TmS g (giNatTy g)))
    (ex : GinE (gsa14SN g d s x) (giNum g X) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gsa14FragValidI d n m x)) (ginBLit g (gsa14FragValidG M N X))
      (TmS g (ginBo g)) := by
  have hK := ginT_NE (gslT_EH hd)
  have hb := ginT_lam hd (ginT_nat hd) (ginT_bool (ginT_NE hd)) (ginT_false (ginT_NE hd))
  have hst := ginT_lam (gslT_EH hd) (ginT_nat (gslT_EH hd)) (ginT_bool hK) (gsa14FragBody_typed hd hm)
  have hLL := gslT_LL hg hd hs
  have hz' := gsa14BSubT hg hd hs hb
  have hs' := gsa14BSubT (gslT_EH hg) (gslT_EH hd) hLL hst
  have er := (gslS_recSub hg hd hs hb hst hn).trans
    ((gslCongRec ginNB ginT_NB ginNBSub hg (.refl hz') (.refl hs') en (gslT_subN hg hd hs hn)).trans
      (gsa14BIterSub hg hd hs hb hst N).symm)
  have hrun : gsa14BRun g (gsa14BSub g d s (gsa14BIter d (gskChkBase d) (gsa14FragStep d m) N))
      (gsa14FragValidG M N) :=
    gsa14BIterCompute hd hb hst (fun k => gsa14FragValidG M k)
      (fun h σ => GinE (gsa14SN h d σ m) (giNum h M) (TmS h (giNatTy h)))
      (fun hG hS _ => gsa14BBaseCompute hG hd hS)
      (fun k hG hS eM hF hR => gsa14FragStepCompute hd hm hG hS eM k hF hR) N hg hs em
  have hrec := ginT_recC ginNB ginT_NB ginNBSub hd hb hst hn
  have hxs := gslT_subN hg hd hs hx
  exact (gslAplSubNB hg hd hs hrec hx).trans ((gslCongApl hg er (.refl hxs) hxs).trans (hrun hxs ex))

end
end Gat
end TreeCalculus

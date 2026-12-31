/-
# The self-describing loop, stage 2: a proof by induction inside the theory

A theorem of `giPres` proved inside `giPres`: a closed term of a Π-type of
identity types, derived as a typing judgement, not a family of instances.

  **`◇ ⊢ λ k. natrec M (refl true) (J C (refl true) (isOp (2m+1)) h) k
        : Π (k : ℕ). Id Bool true (isOp (2k + 1))`**   (`ginOdPf_typed`)

where `isOp n = natrec Bool false (λ m b. ¬ b) n` is stage 1's test "the
coded term is an operation" (parity; codes of operations are the odd numbers
`2 ⟨f, ⌜ts⌝⟩ + 1`), `2k + 1 = succ (natrec ℕ 0 (λ m r. succ (succ r)) k)`, and
the motive is `M = Id Bool true (isOp (2q + 1))`. This is induction inside
the theory, into an identity type:

* base: `isOp 1` computes to `true`, so `refl true : M[⟨0⟩]` by conversion;
* step: from `h : Id Bool true (isOp (2m + 1))`, the goal
  `M[⟨⟨p ∘ p⟩, succ m⟩] = Id Bool true (isOp (2m + 3))` computes to
  `Id Bool true (¬ ¬ isOp (2m + 1))`, which is not the type of `h` (`¬ ¬ b`
  does not reduce for a variable `b`). It is reached by **transport along
  `h` with `J`**: with the motive `C = Id Bool true (¬ ¬ y)` over
  `y : Bool, e : Id Bool true y`, `C[⟨⟨true⟩, refl⟩]` computes to
  `Id Bool true true`, so `J C (refl true) (isOp (2m + 1)) h : C[⟨⟨isOp (2m+1)⟩, h⟩]`.

The derivation is assembled in Lean from the typing rules of
`GatSelfCheckLib` and the one-step equations over variables of
`GatSelfCheckStep`, put together by congruence (the kernel checks it in
seconds). The six conversions it needs (`ginQ1` … `ginQ6`, each "a type of the
proof computes to another") are chains of such steps; running the elaborator
on them directly, even over a variable context, produced derivations of
millions of nodes and did not finish within the kernel's limits.

* `ginOdIdCong`, **`ginOdSub`**   `(Id Bool true (isOp (2n+1)))[σ] = Id Bool true (isOp (2 n[σ] + 1))`
* `ginQ1` … `ginQ6`               the conversions of the base, the step, the hypothesis,
                                  the result, and of the motive of `J`
* `ginT_JC`, `ginT_odId`         the motive of `J` and the identity type are types
* **`ginOdRec_typed`**            `Γ ⊢ natrec … n : Id Bool true (isOp (2n + 1))` for every
                                  context `Γ` and every `n : Tm Γ ℕ`
* **`ginOdPf_typed`**, `ginOdPf_derivable`   the closed theorem
* `ginOd_check`                   so some derivation is accepted by `check` (and by the tree
                                  `gxCheckT`, `ginOd_gx`)

Not proved here. Only this one internal theorem; none about the variable
rule of `GatSelfCheck`. The internal equality `eq` of
`GatSelfCheckSyn` is not shown reflexive inside the theory: `eq` recurses into
`Π ℕ Bool`, applications of the recursion are stuck on variables, and
`TT.pres` has no substitution law for application, only a derived one
(`TT.appSub_derivable`); the instances `(eq n n)[σ]` therefore need
conversions through that derived law, not built here (they are built in
`GatSelfSub`, and reflexivity is proved inside the theory in `GatSelfSubRefl`). (The same holds for
`fst` and `snd`, so for `drop` and `nth`.) The
theorem is about parity of `2k + 1`; that the codes of operations are of
this form holds by definition of the codings (`giCodeTm`, `ginCodeTm`), in
Lean, not in the theory.
-/
import TreeCalculus.GatSelfCheckStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF


/-- `Id Bool true (¬ ¬ isOp (2m + 1))` over the step context. -/
def ginOdNN (G : Tm) : Tm :=
  giIdTy (ginOdE G) (Examples.TT.boolTy (ginOdE G)) (Examples.TT.trueTm (ginOdE G))
    (giNotI (ginOdE G) (giNotI (ginOdE G) (ginOdX G)))

/-! ## The six conversions, from one-step equations -/

section
variable {G E g d s n x b y e : Tm}

/-- Congruence of `Id Bool true (isOp (2n + 1))` in `n`. -/
theorem ginOdIdCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (h : GinE n x (TmS g (giNatTy g))) : GinE (ginOdId g n) (ginOdId g x) (Ty g) :=
  ginCongId hg (ginT_bool hg) (.refl (ginT_true hg))
    (ginCongOdd hg (ginT_succ hg (ginT_dbl hg hn)) (ginCongSucc hg (ginCongDbl hg hn h)))

/-- **`(Id Bool true (isOp (2n + 1)))[σ] = Id Bool true (isOp (2 n[σ] + 1))`.** -/
theorem ginOdSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tySub g d (ginOdId d n) s) (ginOdId g (tmSub g d (giNatTy d) n s)) (Ty g) := by
  have hdb := ginT_dbl hd hn
  have hsc := ginT_succ hd hdb
  have hsub : ∀ {t : Tm}, GinT t (TmS d (giNatTy d)) →
      GinT (tmSub g d (giNatTy d) t s) (TmS g (giNatTy g)) := fun ht =>
    ginConv hg (ginT_tmSub hg hd (ginT_nat hd) ht hs) (ginNatSub hg hd hs)
  have e1 : GinE (tmSub g d (giNatTy d) (giSucc d (ginDblI d n)) s)
      (giSucc g (ginDblI g (tmSub g d (giNatTy d) n s))) (TmS g (giNatTy g)) :=
    .trans (ginSuccSub hg hd hdb hs) (ginCongSucc hg (ginS_dblSub hg hd hs hn))
  have e2 := Derivable.trans (ginS_oddSub hg hd hs hsc) (ginCongOdd hg (hsub hsc) e1)
  exact .trans (ginS_idSubB hg hd hs (ginT_odd hd hsc))
    (ginCongId hg (ginT_bool hg) (.refl (ginT_true hg)) e2)

/-- `M[⟨n⟩] = Id Bool true (isOp (2n + 1))`. -/
theorem ginQ2 (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinE (giRecTyN G (ginOdM G) n) (ginOdId G n) (Ty G) := by
  have hGN := ginT_NE hG
  have hsg := ginT_sgN hG hn
  exact .trans (ginOdSub hG hGN hsg (ginT_qN hG))
    (ginOdIdCong hG (ginConv hG (ginT_tmSub hG hGN (ginT_nat hGN) (ginT_qN hG) hsg)
      (ginNatSub hG hGN hsg)) (ginS_qN hG hn))

/-- `M[⟨0⟩] = Id Bool true true`: `isOp (2·0 + 1)` computes to `true`. -/
theorem ginQ1 (hG : GinT G Con) :
    GinE (giRecTyZ G (ginOdM G))
      (giIdTy G (Examples.TT.boolTy G) (Examples.TT.trueTm G) (Examples.TT.trueTm G)) (Ty G) := by
  have h0 := ginT_zero hG
  have a1 := ginCongOdd hG (ginT_succ hG (ginT_dbl hG h0)) (ginCongSucc hG (ginS_dblZero hG))
  have a2 := ginS_oddSucc hG h0
  have a3 := ginCongNot hG (ginT_odd hG h0) (ginS_oddZero hG)
  exact .trans (ginQ2 hG h0) (ginCongId hG (ginT_bool hG) (.refl (ginT_true hG))
    (.trans a1 (.trans a2 (.trans a3 (ginS_notF hG)))))

/-- `M[p] = Id Bool true (isOp (2m + 1))`: the type of the hypothesis. -/
theorem ginQ4 (hG : GinT G Con) :
    GinE (tySub (ginOdE G) (giNE G) (ginOdM G) (pS (giNE G) (ginOdM G)))
      (giIdTy (ginOdE G) (Examples.TT.boolTy (ginOdE G)) (Examples.TT.trueTm (ginOdE G)) (ginOdX G))
      (Ty (ginOdE G)) := by
  have hGN := ginT_NE hG
  have hM : GinT (ginOdM G) (Ty (giNE G)) :=
    ginT_id hGN (ginT_bool hGN) (ginT_true hGN)
      (ginT_odd hGN (ginT_succ hGN (ginT_dbl hGN (ginT_qN hG))))
  exact ginOdSub (ginT_ext hGN hM) hGN (ginT_p hGN hM) (ginT_qN hG)

/-- `M[⇑] = Id Bool true (¬ ¬ isOp (2m + 1))`: `isOp (2(m + 1) + 1)` computes two steps. -/
theorem ginQ3 (hG : GinT G Con) : GinE (giRecTyS G (ginOdM G)) (ginOdNN G) (Ty (ginOdE G)) := by
  have hGN := ginT_NE hG
  have hM : GinT (ginOdM G) (Ty (giNE G)) :=
    ginT_id hGN (ginT_bool hGN) (ginT_true hGN)
      (ginT_odd hGN (ginT_succ hGN (ginT_dbl hGN (ginT_qN hG))))
  have hE : GinT (ginOdE G) Con := ginT_ext hGN hM
  have hst := ginT_stepS hG hM
  have hm := ginT_predV hG hM
  have hdm := ginT_dbl hE hm
  have hxs : GinT (tmSub (ginOdE G) (giNE G) (giNatTy (giNE G)) (qS G (giNatTy G)) (giStepS G (ginOdM G)))
      (TmS (ginOdE G) (giNatTy (ginOdE G))) :=
    ginConv hE (ginT_tmSub hE hGN (ginT_nat hGN) (ginT_qN hG) hst) (ginNatSub hE hGN hst)
  have b1 := ginCongOdd hE (ginT_succ hE (ginT_dbl hE (ginT_succ hE hm)))
    (ginCongSucc hE (ginS_dblSucc hE hm))
  have b2 := ginS_oddSucc hE (ginT_succ hE (ginT_succ hE hdm))
  have b3 := ginCongNot hE (ginT_odd hE (ginT_succ hE (ginT_succ hE hdm)))
    (ginS_oddSucc hE (ginT_succ hE hdm))
  exact .trans (ginOdSub hE hGN hst (ginT_qN hG))
    (.trans (ginOdIdCong hE hxs (ginS_qStep hG hM))
      (ginCongId hE (ginT_bool hE) (.refl (ginT_true hE)) (.trans b1 (.trans b2 b3))))

/-- The motive of `J` and its parts are well typed. -/
theorem ginT_JIdM (hE : GinT E Con) :
    GinT (giIdM E (Examples.TT.boolTy E) (Examples.TT.trueTm E)) (Ty (ext E (Examples.TT.boolTy E))) := by
  have hB := ginT_bool hE
  have hEB : GinT (ext E (Examples.TT.boolTy E)) Con := ginT_ext hE hB
  have hp := ginT_p hE hB
  exact ginT_id hEB (ginT_tySub hEB hE hB hp) (ginT_tmSub hEB hE hB (ginT_true hE) hp) (ginT_q hE hB)

theorem ginT_JF (hE : GinT E Con) : GinT (ginJF E) Con :=
  ginT_ext (ginT_ext hE (ginT_bool hE)) (ginT_JIdM hE)

theorem ginT_JY (hE : GinT E Con) : GinT (ginJY E) (TmS (ginJF E) (Examples.TT.boolTy (ginJF E))) := by
  have hEB : GinT (ext E (Examples.TT.boolTy E)) Con := ginT_ext hE (ginT_bool hE)
  have hF := ginT_JF hE
  exact ginConv hF (ginT_tmSub hF hEB (ginT_bool hEB) (ginT_qB hE) (ginT_p hEB (ginT_JIdM hE)))
    (ginBoolSub hF hEB (ginT_p hEB (ginT_JIdM hE)))

theorem ginT_JS (hE : GinT E Con) (hy : GinT y (TmS E (Examples.TT.boolTy E)))
    (he : GinT e (TmS E (giIdTy E (Examples.TT.boolTy E) (Examples.TT.trueTm E) y))) :
    GinT (giJS E (Examples.TT.boolTy E) (Examples.TT.trueTm E) y e) (Sub E (ginJF E)) :=
  ginT_pair hE (ginT_ext hE (ginT_bool hE)) (ginT_JIdM hE) (ginT_sg hE (ginT_bool hE) hy)
    (ginConv hE he (.symm (ginS_idM hE hy)))

/-- `C[⟨⟨y⟩, e⟩] = Id Bool true (¬ ¬ y)`. -/
theorem ginQ6 (hE : GinT E Con) (hy : GinT y (TmS E (Examples.TT.boolTy E)))
    (he : GinT e (TmS E (giIdTy E (Examples.TT.boolTy E) (Examples.TT.trueTm E) y))) :
    GinE (giJTy E (Examples.TT.boolTy E) (Examples.TT.trueTm E) (ginJC E) y e)
      (giIdTy E (Examples.TT.boolTy E) (Examples.TT.trueTm E) (giNotI E (giNotI E y))) (Ty E) := by
  have hF := ginT_JF hE
  have hτ := ginT_JS hE hy he
  have hY := ginT_JY hE
  have hNY := ginT_not hF hY
  have hsubB : ∀ {t : Tm}, GinT t (TmS (ginJF E) (Examples.TT.boolTy (ginJF E))) →
      GinT (tmSub E (ginJF E) (Examples.TT.boolTy (ginJF E)) t
        (giJS E (Examples.TT.boolTy E) (Examples.TT.trueTm E) y e)) (TmS E (Examples.TT.boolTy E)) :=
    fun ht => ginConv hE (ginT_tmSub hE hF (ginT_bool hF) ht hτ) (ginBoolSub hE hF hτ)
  have c2 := ginS_notSub hE hF hτ hNY
  have c3 := ginCongNot hE (hsubB hNY) (ginS_notSub hE hF hτ hY)
  have c4 := ginCongNot hE (ginT_not hE (hsubB hY)) (ginCongNot hE (hsubB hY) (ginS_yJ hE hy he))
  exact .trans (ginS_idSubB hE hF hτ (ginT_not hF hNY))
    (ginCongId hE (ginT_bool hE) (.refl (ginT_true hE)) (.trans c2 (.trans c3 c4)))

/-- `C[⟨⟨true⟩, refl true⟩] = Id Bool true true`. -/
theorem ginQ5 (hE : GinT E Con) :
    GinE (giJTy E (Examples.TT.boolTy E) (Examples.TT.trueTm E) (ginJC E) (Examples.TT.trueTm E)
        (giRefl E (Examples.TT.boolTy E) (Examples.TT.trueTm E)))
      (giIdTy E (Examples.TT.boolTy E) (Examples.TT.trueTm E) (Examples.TT.trueTm E)) (Ty E) := by
  have hT := ginT_true hE
  have h6 := ginQ6 hE hT (ginT_refl hE (ginT_bool hE) hT)
  exact .trans h6 (ginCongId hE (ginT_bool hE) (.refl hT)
    (.trans (ginCongNot hE (ginT_not hE hT) (ginS_notT hE)) (ginS_notF hE)))

/-! ## The derivation -/

/-- The motive of `J` is a type over `E.Bool.Id(Bool[p], true[p], q)`. -/
theorem ginT_JC (hE : GinT E Con) : GinT (ginJC E) (Ty (ginJF E)) := by
  have hF := ginT_JF hE
  exact ginT_id hF (ginT_bool hF) (ginT_true hF) (ginT_not hF (ginT_not hF (ginT_JY hE)))

theorem ginT_odId (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (ginOdId G n) (Ty G) :=
  ginT_id hG (ginT_bool hG) (ginT_true hG) (ginT_odd hG (ginT_succ hG (ginT_dbl hG hn)))

/-- **The induction, over any context**: for `n : Tm Γ ℕ`,
`Γ ⊢ natrec M (refl true) (J …) n : Id Bool true (isOp (2n + 1))`. -/
theorem ginOdRec_typed (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (ginOdRec G n) (TmS G (ginOdId G n)) := by
  have hGN := ginT_NE hG
  have hM : GinT (ginOdM G) (Ty (giNE G)) := ginT_odId hGN (ginT_qN hG)
  have hE : GinT (ginOdE G) Con := ginT_ext hGN hM
  have hB := ginT_bool hE
  have hT := ginT_true hE
  have hX : GinT (ginOdX G) (TmS (ginOdE G) (Examples.TT.boolTy (ginOdE G))) :=
    ginT_odd hE (ginT_succ hE (ginT_dbl hE (ginT_predV hG hM)))
  have hH : GinT (ginOdH G) (TmS (ginOdE G) (giIdTy (ginOdE G) (Examples.TT.boolTy (ginOdE G))
      (Examples.TT.trueTm (ginOdE G)) (ginOdX G))) :=
    ginConv hE (ginT_q hGN hM) (ginQ4 hG)
  have hd := ginConv hE (ginT_refl hE hB hT) (.symm (ginQ5 hE))
  have hJ := ginT_J hE hB hT (ginT_JC hE) hd hX hH
  have hstep : GinT (ginNotNot (ginOdE G) (ginOdX G) (ginOdH G))
      (TmS (ginOdE G) (giRecTyS G (ginOdM G))) :=
    ginConv hE (ginConv hE hJ (ginQ6 hE hX hH)) (.symm (ginQ3 hG))
  have hz : GinT (giRefl G (Examples.TT.boolTy G) (Examples.TT.trueTm G))
      (TmS G (giRecTyZ G (ginOdM G))) :=
    ginConv hG (ginT_refl hG (ginT_bool hG) (ginT_true hG)) (.symm (ginQ1 hG))
  exact ginConv hG (ginT_rec hG hM hz hstep hn) (ginQ2 hG hn)

/-- The same as a closed function over any context. -/
theorem ginOdPf_typedG (hG : GinT G Con) : GinT (ginOdPf G) (TmS G (ginOdTy G)) :=
  ginT_lam hG (ginT_nat hG) (ginT_odId (ginT_NE hG) (ginT_qN hG))
    (ginOdRec_typed (ginT_NE hG) (ginT_qN hG))

end

/-- **An internal theorem**: `◇ ⊢ λ k. natrec … : Π (k : ℕ). Id Bool true (isOp (2k + 1))`. -/
theorem ginOdPf_typed : GinT (ginOdPf Examples.TT.emp) (TmS Examples.TT.emp (ginOdTy Examples.TT.emp)) :=
  ginOdPf_typedG ginT_emp

def ginOdJ : Judgement := .tm [] (ginOdPf Examples.TT.emp) (TmS Examples.TT.emp (ginOdTy Examples.TT.emp))

theorem ginOdPf_derivable : Derivable giPres ginOdJ := ginOdPf_typed

/-- So `check` accepts some derivation of it … -/
theorem ginOd_check : ∃ d, check giPres ginOdJ d = true := check_complete ginOdPf_derivable

/-- … and so does the runnable checker tree. -/
theorem ginOd_gx : ∃ d, Tree.Eval gxCheckT (gtEnc giPres ginOdJ d) Tree.tt := by
  obtain ⟨d, hd⟩ := ginOd_check
  exact ⟨d, gxCheckT_tt.2 hd⟩

end Gat
end TreeCalculus

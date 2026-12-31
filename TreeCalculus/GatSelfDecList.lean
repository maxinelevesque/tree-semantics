/-
# Decoding inside the theory: `drop` and `nth` on coded lists

The list operations of `GatSelfCheckSyn` (`tail n = snd (unpair (pred n))`,
`head n = fst (unpair (pred n))`, `drop l i` the `i`-th iterate of `tail`, a
`natrec` on `i`, and `nth l i = head (drop l i)`) are proved correct **inside**
`giPres` against the coding of lists of `GatSelfCheckCode`: the empty list is
`0` and `x :: l` is `cons x l = succ ⟨x, l⟩` (`gsiCons`, the internal form of
`ginCodeList`'s `⟨⌜x⌝, ⌜xs⌝⟩ + 1`, with the internal pairing `gsePair`). Each
statement is one closed derivable judgement of `giPres`:

* **`tail (cons x l) = l`**, **`head (cons x l) = x`** (`gsiTlCons_typed`, `gsiHdCons_typed`);
* **`drop 0 i = 0`** (`gsiD0_typed`), and `drop l 0 = l` holds judgementally (`gsiDropZ`);
* **`drop (cons x l) (succ i) = drop l i`** (`gsiDCons_typed`);
* **`nth (cons x l) 0 = x`**, **`nth (cons x l) (succ i) = nth l i`**
  (`gsiNthC0_typed`, `gsiNthCS_typed`).

These are the defining equations of `List.drop` and of lookup, read on codes,
so they say inside the theory what `ginDrop_code` and `ginNth_code` say about
the Lean functions. The two heads follow from `GatSelfDecPair` (`tail (cons x l)`
computes to `snd (unpair ⟨x, l⟩)`). The step needs `drop l (succ i) = drop (tail l) i`
(`gsiT_DTlRec`), an induction on `i` with `l` as a parameter: at `0` both sides
compute to `tail l`; at `succ i` the left computes to `tail (drop l (succ i))`,
the right to `tail (drop (tail l) i)`, and `ap tail` of the hypothesis closes it.
`drop 0 i = 0` is an induction too, since `tail 0` computes to `0`.

* `gsiCons`, `gsiTlSub`, `gsiHdSub`, `gsiCongTl`, `gsiCongHd`, `gsiDropSub`, `gsiCongDrop`,
  `gsiDropZ`, `gsiDropS`, `gsiTl0`, `gsiTlCons_eq`, `gsiHdCons_eq`
                                  substitution, congruence and computation
* `gsiApN`, `gsiT_apN`            `ap` of a function given as a term over `X.ℕ`
* `gsiDTlF`, `gsiDTlRec`, **`gsiT_DTlRec`**   `drop l (succ i) = drop (tail l) i`
* `gsiD0F`, `gsiD0Rec`, **`gsiT_D0Rec`**   `drop 0 i = 0`
* `gsiDConsBody`, **`gsiT_DConsBody`**, `gsiNthCSBody`, **`gsiT_NthCSBody`**,
  `gsiT_TlConsBody`, `gsiT_HdConsBody`, `gsiT_NthC0Body`   over any context
* **`gsiTlCons_typed`**, **`gsiHdCons_typed`**, **`gsiD0_typed`**, **`gsiDCons_typed`**,
  **`gsiNthC0_typed`**, **`gsiNthCS_typed`**   the closed theorems

Not proved here. The link from the numerals of codes to `cons`: the numeral
`⌜x :: xs⌝` of `GatSelfCheck` (`succⁿ 0`) is judgementally equal to
`cons ⌜x⌝ ⌜xs⌝` (both compute to the same numeral), but that equation is not
derived here, for any list; so the statements are about lists built with
`cons`, uniformly in the entries, not about numerals. Nothing about the closed
function `ginNthF` applied (only about the terms `nth`, `drop` applied).
-/
import TreeCalculus.GatSelfDecPair
import TreeCalculus.GatSelfEqVar

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- **`cons x l = succ ⟨x, l⟩`**, the code of `x :: l`. -/
def gsiCons (g x l : Tm) : Tm := giSucc g (gsePair g x l)

/-- `ap f` for `f = t` a term over `X.ℕ`: from `h : Id ℕ u v`, `Id ℕ t[⟨u⟩] t[⟨v⟩]`. -/
def gsiApN (X t u v h : Tm) : Tm :=
  gseTrN X (giNatTy X) u (gseAtN X (giNatTy X) t u) t (giRefl X (giNatTy X) (gseAtN X (giNatTy X) t u)) v h

/-- `tail q`, `head q` and `drop q i[p]` over `X.ℕ`. -/
def gsiTlQ (X : Tm) : Tm := ginTlI (giNE X) (qS X (giNatTy X))
def gsiHdQ (X : Tm) : Tm := ginHdI (giNE X) (qS X (giNatTy X))
def gsiDropQ (X i : Tm) : Tm := ginDropI (giNE X) (qS X (giNatTy X)) (gseWN X i)

section
variable {g d s n n' x l i u v t h X c m : Tm}

theorem gsiT_cons (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hl : GinT l (TmS g (giNatTy g))) :
    GinT (gsiCons g x l) (TmS g (giNatTy g)) := ginT_succ hg (gseT_pair hg hx hl)

theorem gsiT_apN (hX : GinT X Con) (ht : GinT t (TmS (giNE X) (giNatTy (giNE X))))
    (hu : GinT u (TmS X (giNatTy X))) (hv : GinT v (TmS X (giNatTy X))) (hh : GinT h (TmS X (gseIdN X u v))) :
    GinT (gsiApN X t u v h)
      (TmS X (gseIdN X (gseAtN X (giNatTy X) t u) (gseAtN X (giNatTy X) t v))) := by
  have hc := gseT_atN hX (ginT_nat hX) ht hu
  exact gseT_trN hX (ginT_nat hX) hu hc ht (ginT_refl hX (ginT_nat hX) hc) hv hh

/-! ## Substitution, congruence, computation -/

theorem gsiCongTl (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (e : GinE n n' (TmS g (giNatTy g))) :
    GinE (ginTlI g n) (ginTlI g n') (TmS g (giNatTy g)) :=
  gseCongSnd hg (ginT_unpair hg (ginT_pred hg hn)) (gseCongUnpair hg (ginT_pred hg hn) (gslCongPred hg hn e))

theorem gsiCongHd (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (e : GinE n n' (TmS g (giNatTy g))) :
    GinE (ginHdI g n) (ginHdI g n') (TmS g (giNatTy g)) :=
  gseCongFst hg (gseCongUnpair hg (ginT_pred hg hn) (gslCongPred hg hn e))

/-- `(tail n)[σ] = tail (n[σ])`. -/
theorem gsiTlSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (ginTlI d n) s) (ginTlI g (tmSub g d (giNatTy d) n s)) (TmS g (giNatTy g)) := by
  have hpn := ginT_pred hd hn
  have hU := ginT_unpair hd hpn
  exact (gseSndSubST hg hd hs hU).trans (gseCongSnd hg (gsiT_subS hg hd hs hU)
    ((gseUnpairSub hg hd hs hpn).trans
      (gseCongUnpair hg (gslT_subN hg hd hs hpn) (gslS_predSub hg hd hs hn))))

/-- `(head n)[σ] = head (n[σ])`. -/
theorem gsiHdSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (ginHdI d n) s) (ginHdI g (tmSub g d (giNatTy d) n s)) (TmS g (giNatTy g)) := by
  have hpn := ginT_pred hd hn
  have hU := ginT_unpair hd hpn
  exact (gseFstSubST hg hd hs hU).trans (gseCongFst hg
    ((gseUnpairSub hg hd hs hpn).trans
      (gseCongUnpair hg (gslT_subN hg hd hs hpn) (gslS_predSub hg hd hs hn))))

theorem gsiT_dropStep (hg : GinT g Con) :
    GinT (ginTlI (gseEN g) (giRV g (giMotN g))) (TmS (gseEN g) (giNatTy (gseEN g))) :=
  ginT_tl (gseT_EN hg) (gseT_rv hg)

theorem gsiCongDrop {l' i' : Tm} (hg : GinT g Con) (hi : GinT i (TmS g (giNatTy g)))
    (el : GinE l l' (TmS g (giNatTy g))) (ei : GinE i i' (TmS g (giNatTy g))) :
    GinE (ginDropI g l i) (ginDropI g l' i') (TmS g (giNatTy g)) :=
  gslCongRec giNatTy ginT_nat ginNatSub hg el (.refl (gsiT_dropStep hg)) ei hi

/-- `(drop l i)[σ] = drop (l[σ]) (i[σ])`. -/
theorem gsiDropSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hl : GinT l (TmS d (giNatTy d))) (hi : GinT i (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (ginDropI d l i) s)
      (ginDropI g (tmSub g d (giNatTy d) l s) (tmSub g d (giNatTy d) i s)) (TmS g (giNatTy g)) := by
  have hEg := gseT_EN hg
  have hEd := gseT_EN hd
  have hL := gseT_LLN hg hd hs
  have his := gslT_subN hg hd hs hi
  have estep := (gsiTlSub hEg hEd hL (gseT_rv hd)).trans
    (gsiCongTl hEg (gslT_subN hEg hEd hL (gseT_rv hd)) (gseS_rLiftN hg hd hs))
  exact (gseS_recSubN hg hd hs hl (gsiT_dropStep hd) hi).trans
    (gslCongRec giNatTy ginT_nat ginNatSub hg (.refl (gslT_subN hg hd hs hl)) estep (.refl his) his)

/-- `drop l 0 = l`, judgemental. -/
theorem gsiDropZ (hg : GinT g Con) (hl : GinT l (TmS g (giNatTy g))) :
    GinE (ginDropI g l (giZero g)) l (TmS g (giNatTy g)) :=
  gseS_recZeroN hg hl (gsiT_dropStep hg)

/-- **`drop l (succ i) = tail (drop l i)`**, judgemental. -/
theorem gsiDropS (hg : GinT g Con) (hl : GinT l (TmS g (giNatTy g))) (hi : GinT i (TmS g (giNatTy g))) :
    GinE (ginDropI g l (giSucc g i)) (ginTlI g (ginDropI g l i)) (TmS g (giNatTy g)) := by
  have hw := ginT_drop hg hl hi
  have hτ := gseT_RPN hg hi hw
  exact (gseS_recSuccN hg hl (gsiT_dropStep hg) hi).trans
    ((gsiTlSub hg (gseT_EN hg) hτ (gseT_rv hg)).trans
      (gsiCongTl hg (gslT_subN hg (gseT_EN hg) hτ (gseT_rv hg)) (gseS_rPairN hg hi hw)))

/-- `tail 0 = 0`, judgemental. -/
theorem gsiTl0 (hg : GinT g Con) : GinE (ginTlI g (giZero g)) (giZero g) (TmS g (giNatTy g)) := by
  have h0 := ginT_zero hg
  have ep : GinE (giPredI g (giZero g)) (giZero g) (TmS g (giNatTy g)) :=
    gseS_recZeroN hg h0 (ginT_predV hg (ginT_nat (ginT_NE hg)))
  have hp := ginT_pred hg h0
  exact (gseCongSnd hg (ginT_unpair hg hp) ((gseCongUnpair hg hp ep).trans (gseUnpairZ hg))).trans
    (gseS_sndPrST hg h0 h0)

/-- `tail (cons x l) = snd (unpair ⟨x, l⟩)`, judgemental. -/
theorem gsiTlCons_eq (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hl : GinT l (TmS g (giNatTy g))) :
    GinE (ginTlI g (gsiCons g x l)) (ginSnd g (ginUnpairI g (gsePair g x l))) (TmS g (giNatTy g)) := by
  have hp := gseT_pair hg hx hl
  have hpc := ginT_pred hg (ginT_succ hg hp)
  exact gseCongSnd hg (ginT_unpair hg hpc) (gseCongUnpair hg hpc (gslS_predSucc hg hp))

/-- `head (cons x l) = fst (unpair ⟨x, l⟩)`, judgemental. -/
theorem gsiHdCons_eq (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hl : GinT l (TmS g (giNatTy g))) :
    GinE (ginHdI g (gsiCons g x l)) (ginFst g (ginUnpairI g (gsePair g x l))) (TmS g (giNatTy g)) := by
  have hp := gseT_pair hg hx hl
  have hpc := ginT_pred hg (ginT_succ hg hp)
  exact gseCongFst hg (gseCongUnpair hg hpc (gslS_predSucc hg hp))

theorem gsiAtTlQ (hX : GinT X Con) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (gseAtN X (giNatTy X) (gsiTlQ X) u) (ginTlI X u) (TmS X (giNatTy X)) := by
  have hXN := ginT_NE hX
  have hσ := ginT_sgN hX hu
  exact (gsiTlSub hX hXN hσ (ginT_qN hX)).trans (gsiCongTl hX (gslT_subN hX hXN hσ (ginT_qN hX)) (ginS_qN hX hu))

theorem gsiAtHdQ (hX : GinT X Con) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (gseAtN X (giNatTy X) (gsiHdQ X) u) (ginHdI X u) (TmS X (giNatTy X)) := by
  have hXN := ginT_NE hX
  have hσ := ginT_sgN hX hu
  exact (gsiHdSub hX hXN hσ (ginT_qN hX)).trans (gsiCongHd hX (gslT_subN hX hXN hσ (ginT_qN hX)) (ginS_qN hX hu))

theorem gsiAtDropQ (hX : GinT X Con) (hi : GinT i (TmS X (giNatTy X))) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (gseAtN X (giNatTy X) (gsiDropQ X i) u) (ginDropI X u i) (TmS X (giNatTy X)) := by
  have hXN := ginT_NE hX
  have hσ := ginT_sgN hX hu
  exact (gsiDropSub hX hXN hσ (ginT_qN hX) (gseT_WN hX hi)).trans
    (gsiCongDrop hX (gslT_subN hX hXN hσ (gseT_WN hX hi)) (ginS_qN hX hu) (gseS_wkSgN hX (ginT_nat hX) hi hu))

theorem gsiT_tlQ (hX : GinT X Con) : GinT (gsiTlQ X) (TmS (giNE X) (giNatTy (giNE X))) :=
  ginT_tl (ginT_NE hX) (ginT_qN hX)

theorem gsiT_hdQ (hX : GinT X Con) : GinT (gsiHdQ X) (TmS (giNE X) (giNatTy (giNE X))) :=
  ginT_hd (ginT_NE hX) (ginT_qN hX)

theorem gsiT_dropQ (hX : GinT X Con) (hi : GinT i (TmS X (giNatTy X))) :
    GinT (gsiDropQ X i) (TmS (giNE X) (giNatTy (giNE X))) :=
  ginT_drop (ginT_NE hX) (ginT_qN hX) (gseT_WN hX hi)

end

/-! ## `drop l (succ i) = drop (tail l) i` -/

/-- `Id ℕ (drop c (succ i)) (drop (tail c) i)`, a family in `c` and `i`. -/
def gsiDTlF (g c i : Tm) : Tm := gseIdN g (ginDropI g c (giSucc g i)) (ginDropI g (ginTlI g c) i)

theorem gsiDTlF_fam : GseFam2 gsiDTlF where
  ty := fun hg hc hi => gseIdN_fam.ty hg (ginT_drop hg hc (ginT_succ hg hi)) (ginT_drop hg (ginT_tl hg hc) hi)
  sub := fun hg hd hs hc hi => by
    have h1 := ginT_drop hd hc (ginT_succ hd hi)
    have h2 := ginT_drop hd (ginT_tl hd hc) hi
    have his := gslT_subN hg hd hs hi
    exact (gseIdN_fam.sub hg hd hs h1 h2).trans
      (gseIdN_fam.cong hg (gslT_subN hg hd hs h1) (gslT_subN hg hd hs h2)
        ((gsiDropSub hg hd hs hc (ginT_succ hd hi)).trans
          (gsiCongDrop hg (gslT_subN hg hd hs (ginT_succ hd hi)) (.refl (gslT_subN hg hd hs hc))
            (ginSuccSub hg hd hi hs)))
        ((gsiDropSub hg hd hs (ginT_tl hd hc) hi).trans
          (gsiCongDrop hg his (gsiTlSub hg hd hs hc) (.refl his))))
  cong := fun hg hc hi ec ei =>
    gseIdN_fam.cong hg (ginT_drop hg hc (ginT_succ hg hi)) (ginT_drop hg (ginT_tl hg hc) hi)
      (gsiCongDrop hg (ginT_succ hg hi) ec (ginCongSucc hg ei)) (gsiCongDrop hg hi (gsiCongTl hg hc ec) ei)

/-- The step: `ap tail h`. -/
def gsiDTlStep (E c m h : Tm) : Tm :=
  gsiApN E (gsiTlQ E) (ginDropI E c (giSucc E m)) (ginDropI E (ginTlI E c) m) h

/-- The proof `natrec … (refl (tail c)) (ap tail h) i`. -/
def gsiDTlRec (Y c i : Tm) : Tm :=
  giRec Y (gseMP gsiDTlF Y c) (giRefl Y (giNatTy Y) (ginTlI Y c))
    (gsiDTlStep (gseEP gsiDTlF Y c) (gseXW gsiDTlF Y c) (gsePVP gsiDTlF Y c) (qS (giNE Y) (gseMP gsiDTlF Y c))) i

section
variable {E Y c m h i : Tm}

theorem gsiT_DTlStep (hE : GinT E Con) (hc : GinT c (TmS E (giNatTy E))) (hm : GinT m (TmS E (giNatTy E)))
    (hh : GinT h (TmS E (gsiDTlF E c m))) : GinT (gsiDTlStep E c m h) (TmS E (gsiDTlF E c (giSucc E m))) := by
  have hsm := ginT_succ hE hm
  have hu := ginT_drop hE hc hsm
  have htc := ginT_tl hE hc
  have hv := ginT_drop hE htc hm
  exact ginConv hE (gsiT_apN hE (gsiT_tlQ hE) hu hv hh)
    (ginCongId hE (ginT_nat hE) ((gsiAtTlQ hE hu).trans (gsiDropS hE hc hsm).symm)
      ((gsiAtTlQ hE hv).trans (gsiDropS hE htc hm).symm))

/-- **`drop c (succ i) = drop (tail c) i`, over any context.** -/
theorem gsiT_DTlRec (hY : GinT Y Con) (hc : GinT c (TmS Y (giNatTy Y))) (hi : GinT i (TmS Y (giNatTy Y))) :
    GinT (gsiDTlRec Y c i) (TmS Y (gsiDTlF Y c i)) := by
  have h0 := ginT_zero hY
  have htc := ginT_tl hY hc
  have e1 := (gsiDropS hY hc h0).trans (gsiCongTl hY (ginT_drop hY hc h0) (gsiDropZ hY hc))
  have hz : GinT (giRefl Y (giNatTy Y) (ginTlI Y c)) (TmS Y (gsiDTlF Y c (giZero Y))) :=
    ginConv hY (ginT_refl hY (ginT_nat hY) htc) (ginCongId hY (ginT_nat hY) e1.symm (gsiDropZ hY htc).symm)
  exact gseIndP gsiDTlF_fam hY hc hz
    (gsiT_DTlStep (gseT_EP gsiDTlF_fam hY hc) (gseT_XW gsiDTlF_fam hY hc) (gseT_PVP gsiDTlF_fam hY hc)
      (gseIndP_hyp gsiDTlF_fam hY hc)) hi

end

/-! ## `drop 0 i = 0` -/

/-- `Id ℕ (drop 0 i) 0`. -/
def gsiD0F (g i : Tm) : Tm := gseIdN g (ginDropI g (giZero g) i) (giZero g)

theorem gsiD0F_fam : GseFam gsiD0F where
  ty := fun hg hi => gseIdN_fam.ty hg (ginT_drop hg (ginT_zero hg) hi) (ginT_zero hg)
  sub := fun hg hd hs hi => by
    have h1 := ginT_drop hd (ginT_zero hd) hi
    have his := gslT_subN hg hd hs hi
    exact (gseIdN_fam.sub hg hd hs h1 (ginT_zero hd)).trans
      (gseIdN_fam.cong hg (gslT_subN hg hd hs h1) (gslT_subN hg hd hs (ginT_zero hd))
        ((gsiDropSub hg hd hs (ginT_zero hd) hi).trans (gsiCongDrop hg his (ginZeroSub hg hd hs) (.refl his)))
        (ginZeroSub hg hd hs))
  cong := fun hg hi e => gseIdN_fam.cong hg (ginT_drop hg (ginT_zero hg) hi) (ginT_zero hg)
    (gsiCongDrop hg hi (.refl (ginT_zero hg)) e) (.refl (ginT_zero hg))

def gsiD0Step (E m h : Tm) : Tm := gsiApN E (gsiTlQ E) (ginDropI E (giZero E) m) (giZero E) h
def gsiD0Rec (G i : Tm) : Tm :=
  giRec G (gseM gsiD0F G) (giRefl G (giNatTy G) (giZero G))
    (gsiD0Step (gseE gsiD0F G) (gsePV gsiD0F G) (qS (giNE G) (gseM gsiD0F G))) i

section
variable {E G m h i : Tm}

theorem gsiT_D0Step (hE : GinT E Con) (hm : GinT m (TmS E (giNatTy E))) (hh : GinT h (TmS E (gsiD0F E m))) :
    GinT (gsiD0Step E m h) (TmS E (gsiD0F E (giSucc E m))) := by
  have h0 := ginT_zero hE
  have hu := ginT_drop hE h0 hm
  exact ginConv hE (gsiT_apN hE (gsiT_tlQ hE) hu h0 hh)
    (ginCongId hE (ginT_nat hE) ((gsiAtTlQ hE hu).trans (gsiDropS hE h0 hm).symm)
      ((gsiAtTlQ hE h0).trans (gsiTl0 hE)))

/-- **`drop 0 i = 0`, over any context.** -/
theorem gsiT_D0Rec (hG : GinT G Con) (hi : GinT i (TmS G (giNatTy G))) :
    GinT (gsiD0Rec G i) (TmS G (gsiD0F G i)) := by
  have h0 := ginT_zero hG
  have hz : GinT (giRefl G (giNatTy G) (giZero G)) (TmS G (gsiD0F G (giZero G))) :=
    ginConv hG (ginT_refl hG (ginT_nat hG) h0) (ginCongId hG (ginT_nat hG) (gsiDropZ hG h0).symm (.refl h0))
  exact gseInd gsiD0F_fam hG hz
    (gsiT_D0Step (gseT_E gsiD0F_fam hG) (gseT_PV gsiD0F_fam hG) (gseInd_hyp gsiD0F_fam hG)) hi

end

/-! ## `drop` and `nth` on `cons` -/

/-- The statements, over `g` with terms `x l i`. -/
def gsiTlConsF (g x l : Tm) : Tm := gseIdN g (ginTlI g (gsiCons g x l)) l
def gsiHdConsF (g x l : Tm) : Tm := gseIdN g (ginHdI g (gsiCons g x l)) x
def gsiNthC0F (g x l : Tm) : Tm := gseIdN g (ginNthI g (gsiCons g x l) (giZero g)) x
def gsiDConsF (g x l i : Tm) : Tm := gseIdN g (ginDropI g (gsiCons g x l) (giSucc g i)) (ginDropI g l i)
def gsiNthCSF (g x l i : Tm) : Tm := gseIdN g (ginNthI g (gsiCons g x l) (giSucc g i)) (ginNthI g l i)

/-- `trans (drop (cons x l) (succ i) = drop (tail (cons x l)) i) (ap (drop · i) (tail (cons x l) = l))`. -/
def gsiDConsBody (X x l i : Tm) : Tm :=
  gseTrnN X (ginDropI X (gsiCons X x l) (giSucc X i)) (ginDropI X (ginTlI X (gsiCons X x l)) i) (ginDropI X l i)
    (gsiDTlRec X (gsiCons X x l) i)
    (gsiApN X (gsiDropQ X i) (ginTlI X (gsiCons X x l)) l (gsiUPSndBody X x l))
/-- `ap head` of the previous one. -/
def gsiNthCSBody (X x l i : Tm) : Tm :=
  gsiApN X (gsiHdQ X) (ginDropI X (gsiCons X x l) (giSucc X i)) (ginDropI X l i) (gsiDConsBody X x l i)

section
variable {X x l i : Tm}

theorem gsiT_TlConsBody (hX : GinT X Con) (hx : GinT x (TmS X (giNatTy X))) (hl : GinT l (TmS X (giNatTy X))) :
    GinT (gsiUPSndBody X x l) (TmS X (gsiTlConsF X x l)) :=
  ginConv hX (gsiT_UPSndBody hX hx hl) (ginCongId hX (ginT_nat hX) (gsiTlCons_eq hX hx hl).symm (.refl hl))

theorem gsiT_HdConsBody (hX : GinT X Con) (hx : GinT x (TmS X (giNatTy X))) (hl : GinT l (TmS X (giNatTy X))) :
    GinT (gsiUPFstBody X x l) (TmS X (gsiHdConsF X x l)) :=
  ginConv hX (gsiT_UPFstBody hX hx hl) (ginCongId hX (ginT_nat hX) (gsiHdCons_eq hX hx hl).symm (.refl hx))

theorem gsiT_NthC0Body (hX : GinT X Con) (hx : GinT x (TmS X (giNatTy X))) (hl : GinT l (TmS X (giNatTy X))) :
    GinT (gsiUPFstBody X x l) (TmS X (gsiNthC0F X x l)) := by
  have hc := gsiT_cons hX hx hl
  have e : GinE (ginNthI X (gsiCons X x l) (giZero X)) (ginFst X (ginUnpairI X (gsePair X x l)))
      (TmS X (giNatTy X)) :=
    (gsiCongHd hX (ginT_drop hX hc (ginT_zero hX)) (gsiDropZ hX hc)).trans (gsiHdCons_eq hX hx hl)
  exact ginConv hX (gsiT_UPFstBody hX hx hl) (ginCongId hX (ginT_nat hX) e.symm (.refl hx))

/-- **`drop (cons x l) (succ i) = drop l i`, over any context.** -/
theorem gsiT_DConsBody (hX : GinT X Con) (hx : GinT x (TmS X (giNatTy X))) (hl : GinT l (TmS X (giNatTy X)))
    (hi : GinT i (TmS X (giNatTy X))) : GinT (gsiDConsBody X x l i) (TmS X (gsiDConsF X x l i)) := by
  have hc := gsiT_cons hX hx hl
  have htc := ginT_tl hX hc
  have h1 := gsiT_DTlRec hX hc hi
  have h2 := ginConv hX (gsiT_apN hX (gsiT_dropQ hX hi) htc hl (gsiT_TlConsBody hX hx hl))
    (ginCongId hX (ginT_nat hX) (gsiAtDropQ hX hi htc) (gsiAtDropQ hX hi hl))
  exact gseT_trnN hX (ginT_drop hX hc (ginT_succ hX hi)) (ginT_drop hX htc hi) (ginT_drop hX hl hi) h1 h2

/-- **`nth (cons x l) (succ i) = nth l i`, over any context.** -/
theorem gsiT_NthCSBody (hX : GinT X Con) (hx : GinT x (TmS X (giNatTy X))) (hl : GinT l (TmS X (giNatTy X)))
    (hi : GinT i (TmS X (giNatTy X))) : GinT (gsiNthCSBody X x l i) (TmS X (gsiNthCSF X x l i)) := by
  have hc := gsiT_cons hX hx hl
  have hu := ginT_drop hX hc (ginT_succ hX hi)
  have hv := ginT_drop hX hl hi
  exact ginConv hX (gsiT_apN hX (gsiT_hdQ hX) hu hv (gsiT_DConsBody hX hx hl hi))
    (ginCongId hX (ginT_nat hX) (gsiAtHdQ hX hu) (gsiAtHdQ hX hv))

end

/-! ## The closed theorems -/

/-- **`tail (cons x l) = l`**: `◇ ⊢ … : Π (x l : ℕ). Id ℕ (tail (cons x l)) l`. -/
theorem gsiTlCons_typed :
    GinT (gsiLam2 gsiTlConsF gsiUPSndBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll2 gsiTlConsF Examples.TT.emp)) :=
  gsiLam2_typed (fun hX hx hl => gseIdN_fam.ty hX (ginT_tl hX (gsiT_cons hX hx hl)) hl) ginT_emp
    (fun hX hx hl => gsiT_TlConsBody hX hx hl)

/-- **`head (cons x l) = x`**: `◇ ⊢ … : Π (x l : ℕ). Id ℕ (head (cons x l)) x`. -/
theorem gsiHdCons_typed :
    GinT (gsiLam2 gsiHdConsF gsiUPFstBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll2 gsiHdConsF Examples.TT.emp)) :=
  gsiLam2_typed (fun hX hx hl => gseIdN_fam.ty hX (ginT_hd hX (gsiT_cons hX hx hl)) hx) ginT_emp
    (fun hX hx hl => gsiT_HdConsBody hX hx hl)

/-- **`nth (cons x l) 0 = x`**: `◇ ⊢ … : Π (x l : ℕ). Id ℕ (nth (cons x l) 0) x`. -/
theorem gsiNthC0_typed :
    GinT (gsiLam2 gsiNthC0F gsiUPFstBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll2 gsiNthC0F Examples.TT.emp)) :=
  gsiLam2_typed (fun hX hx hl => gseIdN_fam.ty hX (ginT_nth hX (gsiT_cons hX hx hl) (ginT_zero hX)) hx) ginT_emp
    (fun hX hx hl => gsiT_NthC0Body hX hx hl)

/-- **`drop 0 i = 0`**: `◇ ⊢ λ i. natrec … : Π (i : ℕ). Id ℕ (drop 0 i) 0`. -/
theorem gsiD0_typed :
    GinT (Examples.TT.lamTm Examples.TT.emp giN0 (gsiD0F giG1 giV1) (gsiD0Rec giG1 giV1))
      (TmS Examples.TT.emp (Examples.TT.piTy Examples.TT.emp giN0 (gsiD0F giG1 giV1))) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (gsiD0F_fam.ty ginT_G1 ginT_V1) (gsiT_D0Rec ginT_G1 ginT_V1)

/-- **`drop (cons x l) (succ i) = drop l i`**:
`◇ ⊢ … : Π (x l i : ℕ). Id ℕ (drop (cons x l) (succ i)) (drop l i)`. -/
theorem gsiDCons_typed :
    GinT (gseLam3 gsiDConsF gsiDConsBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll3 gsiDConsF Examples.TT.emp)) :=
  gseLam3_typed ginT_emp
    (fun hX hx hl hi => gseIdN_fam.ty hX (ginT_drop hX (gsiT_cons hX hx hl) (ginT_succ hX hi)) (ginT_drop hX hl hi))
    (fun hX hx hl hi => gsiT_DConsBody hX hx hl hi)

/-- **`nth (cons x l) (succ i) = nth l i`**:
`◇ ⊢ … : Π (x l i : ℕ). Id ℕ (nth (cons x l) (succ i)) (nth l i)`. -/
theorem gsiNthCS_typed :
    GinT (gseLam3 gsiNthCSF gsiNthCSBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll3 gsiNthCSF Examples.TT.emp)) :=
  gseLam3_typed ginT_emp
    (fun hX hx hl hi => gseIdN_fam.ty hX (ginT_nth hX (gsiT_cons hX hx hl) (ginT_succ hX hi)) (ginT_nth hX hl hi))
    (fun hX hx hl hi => gsiT_NthCSBody hX hx hl hi)

end Gat
end TreeCalculus

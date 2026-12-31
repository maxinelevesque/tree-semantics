/-
# Restricted numeric proof syntax in the original checker encoding

This recognizer reads the actual `gskCodeD` and judgement layouts. Equation
rules are reflexivity, symmetry, transitivity, binary multiplication
congruence, and the original monoid axiom indices three, four and five.
The two-variable context and carrier are checked literally. Auxiliary
typing certificates remain the responsibility of the actual whole checker.

The global term-syntax budget is carried unchanged through recursive proof
calls. Every equation node checks its original term codes syntactically. The
associativity branch also checks both inner multiplication codes at that
same global syntax budget.
No decoder value or flattened-word equality occurs in this recognizer.

* **`gsa14FragStep_rel`**: the exact restricted numeric grammar preserves
  primitive relations for the same original code operations as the checker.
* **`gsa14FragValid_typed`**: the literal restricted proof-grammar recognizer
  is an actual typed internal Boolean term.

Not proved here. Acceptance of concrete fragment data by this recognizer,
or internal soundness for numeric fragment certificates.
-/
import TreeCalculus.GatSelfAcceptWordStableInd

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14FragAnds (G : GskAlg) : List G.B → G.B
  | [] => G.eq (G.num 0) (G.num 0)
  | b :: bs => gskAnd G b (gsa14FragAnds G bs)

def gsa14FragArgs (G : GskAlg) (t : G.N) : G.N := G.r (G.half t)
def gsa14FragLeft (G : GskAlg) (t : G.N) : G.N := G.hd (gsa14FragArgs G t)
def gsa14FragRight (G : GskAlg) (t : G.N) : G.N := G.hd (G.tl (gsa14FragArgs G t))
def gsa14FragUnit (G : GskAlg) (t : G.N) : G.B :=
  gsa14FragAnds G [G.odd t, G.eq (G.l (G.half t)) (G.num 1), G.isZ (gsa14FragArgs G t)]
def gsa14FragBinary (G : GskAlg) (t : G.N) : G.B :=
  let as := gsa14FragArgs G t
  gsa14FragAnds G [G.odd t, G.eq (G.l (G.half t)) (G.num 2),
    gskNand G (G.isZ as) (G.eq (G.num 0) (G.num 0)),
    gskNand G (G.isZ (G.tl as)) (G.eq (G.num 0) (G.num 0)), G.isZ (G.tl (G.tl as))]

def gsa14FragProblem (G : GskAlg) (a b d : G.N) : G.N :=
  G.pair (gskJTmEq G (G.num (ginCodeCtx gsa14MonCtx2)) a b (G.num (ginCodeSrt Examples.Mon.M))) d

def gsa14FragMul (G : GskAlg) (r : G.N → G.B) (a b dp : G.N) : G.B :=
  let ds1 := G.r dp
  let ds2 := G.r (G.r (G.r ds1))
  gsa14FragAnds G [gsa14FragBinary G a, gsa14FragBinary G b,
    G.eq (G.l dp) (G.num 20), G.eq (G.l (G.r ds1)) (G.num 20), G.eq (G.l ds2) (G.num 19),
    r (gsa14FragProblem G (gsa14FragLeft G a) (gsa14FragLeft G b) (G.l ds1)),
    r (gsa14FragProblem G (gsa14FragRight G a) (gsa14FragRight G b) (G.l (G.r (G.r ds1))))]

def gsa14FragUnitL (G : GskAlg) (a b σ : G.N) : G.B :=
  gsa14FragAnds G [gsa14FragBinary G a, gsa14FragUnit G (gsa14FragLeft G a),
    G.eq (gsa14FragRight G a) b, G.eq (G.hd σ) b, G.isZ (G.tl σ),
    gskNand G (G.isZ σ) (G.eq (G.num 0) (G.num 0))]
def gsa14FragUnitR (G : GskAlg) (a b σ : G.N) : G.B :=
  gsa14FragAnds G [gsa14FragBinary G a, gsa14FragUnit G (gsa14FragRight G a),
    G.eq (gsa14FragLeft G a) b, G.eq (G.hd σ) b, G.isZ (G.tl σ),
    gskNand G (G.isZ σ) (G.eq (G.num 0) (G.num 0))]
def gsa14FragAssoc (G : GskAlg) (termOK : G.N → G.B) (a b σ : G.N) : G.B :=
  let al := gsa14FragLeft G a
  let br := gsa14FragRight G b
  gsa14FragAnds G [gsa14FragBinary G a, gsa14FragBinary G b,
    gsa14FragBinary G al, gsa14FragBinary G br, termOK al, termOK br,
    G.eq (gsa14FragLeft G al) (gsa14FragLeft G b),
    G.eq (gsa14FragRight G al) (gsa14FragLeft G br),
    G.eq (gsa14FragRight G a) (gsa14FragRight G br),
    G.eq (G.hd σ) (gsa14FragLeft G al), G.eq (G.hd (G.tl σ)) (gsa14FragRight G al),
    G.eq (G.hd (G.tl (G.tl σ))) (gsa14FragRight G a), G.isZ (G.tl (G.tl (G.tl σ))),
    gskNand G (G.isZ σ) (G.eq (G.num 0) (G.num 0)),
    gskNand G (G.isZ (G.tl σ)) (G.eq (G.num 0) (G.num 0)),
    gskNand G (G.isZ (G.tl (G.tl σ))) (G.eq (G.num 0) (G.num 0))]
def gsa14FragAx (G : GskAlg) (termOK : G.N → G.B) (a b dp : G.N) : G.B :=
  let k := G.l dp
  let σ := gskF2 G dp
  G.ite (G.eq k (G.num 3)) (gsa14FragUnitL G a b σ)
    (G.ite (G.eq k (G.num 4)) (gsa14FragUnitR G a b σ)
      (G.ite (G.eq k (G.num 5)) (gsa14FragAssoc G termOK a b σ) G.ff))

/-- The finite equation-rule dispatch on already parsed original fields. -/
def gsa14FragRule (G : GskAlg) (termOK : G.N → G.B) (r : G.N → G.B)
    (a b dt dp : G.N) : G.B :=
  G.ite (G.eq dt (G.num 6)) (G.eq a b)
    (G.ite (G.eq dt (G.num 7)) (r (gsa14FragProblem G b a dp))
      (G.ite (G.eq dt (G.num 8))
        (gsa14FragAnds G [r (gsa14FragProblem G a (G.l dp) (gskF2 G dp)),
          r (gsa14FragProblem G (G.l dp) b (gskT2 G dp))])
        (G.ite (G.eq dt (G.num 10)) (gsa14FragMul G r a b dp)
          (G.ite (G.eq dt (G.num 11)) (gsa14FragAx G termOK a b dp) G.ff))))

/-- Exact original rule-tag grammar; no word semantics is inspected. -/
def gsa14FragStepA (G : GskAlg) (termOK : G.N → G.B) (r : G.N → G.B) (x : G.N) : G.B :=
  let jp := G.r (G.l x)
  let a := gskF2 G jp
  let b := gskF3 G jp
  let dt := G.l (G.r x)
  let dp := G.r (G.r x)
  gsa14FragAnds G [G.eq (G.l (G.l x)) (G.num 3),
    G.eq (G.l jp) (G.num (ginCodeCtx gsa14MonCtx2)),
    G.eq (gskT3 G jp) (G.num (ginCodeSrt Examples.Mon.M)), termOK a, termOK b,
    gsa14FragRule G termOK r a b dt dp]

theorem gsa14FragStep_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {termOK r : G.N → G.B} {ft fr : X → C.N → C.B} {x : G.N} {fx : X → C.N}
    (ht : ∀ {a fa}, R.RN a fa → R.RB (termOK a) (fun u => ft u (fa u)))
    (hr : ∀ {a fa}, R.RN a fa → R.RB (r a) (fun u => fr u (fa u))) (hx : R.RN x fx) :
    R.RB (gsa14FragStepA G termOK r x) (fun u => gsa14FragStepA C (ft u) (fr u) (fx u)) := by
  simp only [gsa14FragStepA, gsa14FragRule, gsa14FragProblem, gsa14FragMul, gsa14FragAx,
    gsa14FragUnitL, gsa14FragUnitR, gsa14FragAssoc, gsa14FragBinary, gsa14FragUnit,
    gsa14FragLeft, gsa14FragRight, gsa14FragArgs, gsa14FragAnds,
    gskJTmEq, gskF2, gskF3, gskT2, gskT3, gskAnd, gskNand]
  repeat' (first
    | assumption
    | apply R.ite | apply R.eq | apply R.l | apply R.r | apply R.pair
    | apply R.hd | apply R.tl | apply R.half | apply R.odd | apply R.isZ | apply R.num
    | exact R.ff | apply ht | apply hr)

noncomputable def gsa14FragValidG (m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, x => gsa14FragStepA (gskAlgOf gskNice) (gsa14MonTOKG m) (gsa14FragValidG m n) x

def gsa14FragBody (g m : Tm) : Tm :=
  gsa14FragStepA (gskAlgT (ginEK g)) (gsa14MonTOKI (ginEK g) (gskChkP g m))
    (gskApB (ginEK g) (gskChkR g)) (ginEB g)
def gsa14FragStep (g m : Tm) : Tm :=
  Examples.TT.lamTm (ginEH g) (giNatTy (ginEH g)) (ginBo (ginEK g)) (gsa14FragBody g m)
def gsa14FragValidI (g n m x : Tm) : Tm :=
  gskApB g (giRec g (ginNB (giNE g)) (gskChkBase g) (gsa14FragStep g m) n) x

theorem gsa14FragBody_typed {g m : Tm} (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g))) :
    GinT (gsa14FragBody g m) (TmS (ginEK g) (ginBo (ginEK g))) := by
  have hK := ginT_NE (gslT_EH hg)
  exact gsa14FragStep_rel (gskRelT (ginEK g) hK)
    (ft := fun _ _ => false) (fr := fun _ _ => false) (fx := fun _ => (gskAlgOf gskNice).num 0)
    (fun ha => gsa14MonTOK_typed hK (gskT_chkP hg hm) ha)
    (fun ha => gskT_apB hK (gskT_chkR hg) ha) (gslT_EB hg)

theorem gsa14FragValid_typed {g n m x : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hm : GinT m (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinT (gsa14FragValidI g n m x) (TmS g (ginBo g)) :=
  gskT_apB hg (ginT_recC ginNB ginT_NB ginNBSub hg
    (ginT_lam hg (ginT_nat hg) (ginT_bool (ginT_NE hg)) (ginT_false (ginT_NE hg)))
    (ginT_lam (gslT_EH hg) (ginT_nat (gslT_EH hg)) (ginT_bool (ginT_NE (gslT_EH hg)))
      (gsa14FragBody_typed hg hm)) hn) hx

end Gat
end TreeCalculus

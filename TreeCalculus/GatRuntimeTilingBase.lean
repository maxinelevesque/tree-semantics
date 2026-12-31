/-
# Previous-slot certificates for search-running closed-call agents

**`r14TilingCert_size`** charges the entire framed seed and exactly one node
per previous-slot instruction. **`r14TilingChk_grade`** proves that every
accepted production records exactly its serialized size. The cached step
endpoint contains the literal search-running agent, applied to its exact
certified predecessor call; budgets are reconstructed, never stored per hop.

Not proved here. This module defines the new checker and agent interface;
compiled execution, the literal search fixed point, soundness and runtime
chains are established in subsequent modules. This changes the old checker.
-/
import TreeCalculus.GatTilingShareChain
import TreeCalculus.GatSearchClosedSizedBinary

namespace TreeCalculus
namespace Gat

/-- Pairing with a constant, with a small explicit combinator code. -/
def r14TilingPairT (a : Tree) : Tree :=
  .fork (.stem (.fork .leaf (.stem a))) gtiI

theorem r14TilingPair_run (a z : Tree) :
    Tree.EvalC (r14TilingPairT a) z (.fork a z) 7 := by
  exact (Tree.EvalC.s (Tree.EvalC.k (.stem a) z) (gtiI_run z)
    (Tree.EvalC.stem a z)).cast (by omega)

/-- The new search query carries goal, default, budget and the literal call. -/
def r14TilingQuery (G d kN z : Tree) : Tree := .fork G (.fork d (.fork kN z))

def r14TilingQ (G d kN : Tree) : Tree :=
  gfbComp (r14TilingPairT G) (gfbComp (r14TilingPairT d) (r14TilingPairT kN))

theorem r14TilingQ_run (G d kN z : Tree) :
    Tree.EvalC (r14TilingQ G d kN) z (r14TilingQuery G d kN z) 25 := by
  exact (Tree.EvalC.s (Tree.EvalC.k (r14TilingPairT G) z)
    (Tree.EvalC.s (Tree.EvalC.k (r14TilingPairT d) z)
      (r14TilingPair_run kN z) (r14TilingPair_run d (.fork kN z)))
    (r14TilingPair_run G (.fork d (.fork kN z)))).cast (by omega)

/-- Parameterized agent code; `S` will be the actual new closed search. -/
def r14TilingAgOf (S G d kN : Tree) : Tree :=
  .fork (.stem (.fork (.stem
    (gfbComp (gtiSel d) (gfbComp S (r14TilingQ G d kN)))) Tree.fstT)) Tree.sndT

theorem r14TilingAgOf_of {S G d kN z b T sel r : Tree}
    (hs : Tree.Eval S (r14TilingQuery G d kN z) b)
    (ht : Tree.Eval (gtiSel d) b T)
    (hb : Tree.Eval T (gfbFst z) sel)
    (hr : Tree.Eval sel (gfbSnd z) r) :
    Tree.Eval (r14TilingAgOf S G d kN) z r :=
  Tree.Eval.s
    (Tree.Eval.s (gfbComp_eval (gfbComp_eval (r14TilingQ_run G d kN z).eval hs) ht)
      (gfbFst_run z).eval hb)
    (gfbSnd_run z).eval hr

theorem r14TilingAgOf_inv {S G d kN z r : Tree}
    (h : Tree.Eval (r14TilingAgOf S G d kN) z r) :
    ∃ b T sel, Tree.Eval S (r14TilingQuery G d kN z) b ∧
      Tree.Eval (gtiSel d) b T ∧ Tree.Eval T (gfbFst z) sel ∧
      Tree.Eval sel (gfbSnd z) r := by
  unfold r14TilingAgOf at h
  cases h with
  | s h1 h2 h3 =>
    have he := Tree.Eval.det h2 (gfbSnd_run z).eval
    subst he
    cases h1 with
    | s g1 g2 g3 =>
      have he := Tree.Eval.det g2 (gfbFst_run z).eval
      subst he
      obtain ⟨b,hb,ht⟩ := gfbComp_inv g1
      obtain ⟨q,hq,hs⟩ := gfbComp_inv hb
      have he := Tree.Eval.det hq (r14TilingQ_run G d kN z).eval
      subst he
      exact ⟨b,_,_,hs,ht,g3,h3⟩

/-- The old proof and all endpoint/goal data occur once in the seed. -/
def r14TilingSeed (G B x p : Tree) : Tree := .fork G (.fork B (.fork x p))

def r14TilingCert (seed : Tree) : Nat → Tree
  | 0 => seed
  | n+1 => .stem (r14TilingCert seed n)

theorem r14TilingSeed_size (G B x p : Tree) :
    (r14TilingSeed G B x p).size = G.size+B.size+x.size+p.size+3 := by
  simp only [r14TilingSeed,Tree.size]
  omega

@[simp] theorem r14TilingCert_size (seed : Tree) (n : Nat) :
    (r14TilingCert seed n).size = seed.size+n := by
  induction n with
  | zero => simp [r14TilingCert]
  | succ n ih => simp only [r14TilingCert,Tree.size,ih]; omega

/-- The success tag carries binary grade, goal and the literal call pair. -/
def r14TilingState (kN G B x : Tree) : Tree :=
  .stem (.fork kN (.fork G (.fork B x)))

/-- A seed is checked by the unchanged old checker, at its real stored size. -/
def r14TilingSeedB (G B x p : Tree) : Bool :=
  gpwAccB gpbAx (gpwSizeB p) p (gtiSafe G B x)

def r14TilingSeedOut (t : Tree) : Tree :=
  match t with
  | .fork G (.fork B (.fork x p)) =>
    if r14TilingSeedB G B x p then r14TilingState (gpwSizeB t) G B x else .leaf
  | _ => .leaf

/-- One previous-slot opcode constructs a real search-running parent. -/
def r14TilingNext (S d : Tree) : Tree → Tree
  | .stem (.fork kN (.fork G (.fork B x))) =>
    r14TilingState (gpwInc kN) G (r14TilingAgOf S G d kN) (.fork B x)
  | _ => .leaf

/-- This finite recursive grammar contains no forward or cyclic references. -/
def r14TilingChk (S d : Tree) : Tree → Tree
  | .leaf => .leaf
  | .stem t => r14TilingNext S d (r14TilingChk S d t)
  | .fork G pl => r14TilingSeedOut (.fork G pl)

/-- Exact endpoint equality and the derived budget are both checked. -/
def r14TilingAccB (S d kN target t : Tree) : Bool :=
  match r14TilingChk S d t with
  | .stem (.fork jN (.fork G (.fork B x))) =>
    decide (.fork G (.fork B x) = target) && (gpwLL jN kN).1
  | _ => false

/-- Direct size enumeration; the old height enumeration is never used. -/
def r14TilingSearchB (S G d kN z : Tree) : Bool :=
  (gsc14SizedAll (gpwVal kN)).any (r14TilingAccB S d kN (.fork G z))

/-- Accepted certificate with exact goal/call and a full serialized bound. -/
def r14TilingPrv (S G d : Tree) (K : Nat) (B x : Tree) : Prop :=
  ∃ t jN, r14TilingChk S d t = r14TilingState jN G B x ∧
    t.size ≤ K

theorem r14TilingChk_shape (S d t : Tree) :
    r14TilingChk S d t = .leaf ∨
      ∃ jN G B x, r14TilingChk S d t = r14TilingState jN G B x := by
  induction t with
  | leaf => exact Or.inl rfl
  | stem t ih =>
    rcases ih with h | ⟨jN,G,B,x,h⟩
    · exact Or.inl (by simp [r14TilingChk,h,r14TilingNext])
    · exact Or.inr ⟨gpwInc jN,G,r14TilingAgOf S G d jN,.fork B x,
        by simp [r14TilingChk,h,r14TilingNext,r14TilingState]⟩
  | fork a b ia ib =>
    rcases b with _ | _ | ⟨B,_ | _ | ⟨x,p⟩⟩
    all_goals first
      | exact Or.inl rfl
      | (by_cases hs : r14TilingSeedB a B x p = true
         · exact Or.inr ⟨gpwSizeB (.fork a (.fork B (.fork x p))),a,B,x,
             by simp [r14TilingChk,r14TilingSeedOut,hs]⟩
         · exact Or.inl (by simp [r14TilingChk,r14TilingSeedOut,hs]))

/-- Every accepted grammar production has grade exactly its full tree size. -/
theorem r14TilingChk_grade (S d t : Tree) : ∀ jN G B x,
    r14TilingChk S d t = r14TilingState jN G B x → gpwVal jN = t.size := by
  induction t with
  | leaf => intro jN G B x h; cases h
  | stem t ih =>
    intro jN G B x h
    rcases r14TilingChk_shape S d t with he | ⟨iN,H,A,y,he⟩
    · simp [r14TilingChk,he,r14TilingNext,r14TilingState] at h
    · have hi := ih _ _ _ _ he
      simp only [r14TilingChk,he,r14TilingNext,r14TilingState,Tree.stem.injEq,
        Tree.fork.injEq] at h
      have hj := h.1
      rw [← hj,gpwInc_val,hi]
      rfl
  | fork a b ia ib =>
    intro jN G B x h
    rcases b with _ | _ | ⟨A,_ | _ | ⟨y,p⟩⟩
    all_goals first
      | cases h
      | (by_cases hs : r14TilingSeedB a A y p = true
         · simp only [r14TilingChk,r14TilingSeedOut,hs,ite_true,r14TilingState,
             Tree.stem.injEq,Tree.fork.injEq] at h
           rw [← h.1,gpwSizeB_val]
         · simp [r14TilingChk,r14TilingSeedOut,hs,r14TilingState] at h)

theorem r14TilingAcc_iff (S G d kN B x t : Tree) :
    r14TilingAccB S d kN (.fork G (.fork B x)) t = true ↔
      ∃ jN, r14TilingChk S d t = r14TilingState jN G B x ∧ t.size ≤ gpwVal kN := by
  rcases r14TilingChk_shape S d t with he | ⟨jN,H,A,y,he⟩
  · simp [r14TilingAccB,he,r14TilingState]
  · have hj := r14TilingChk_grade S d t _ _ _ _ he
    simp only [r14TilingAccB,he,r14TilingState,Bool.and_eq_true,decide_eq_true_eq,
      Tree.fork.injEq,gpwLL_eq,hj]
    constructor
    · rintro ⟨⟨rfl,rfl,rfl⟩,hk⟩
      exact ⟨jN,rfl,hk⟩
    · rintro ⟨iN,hi,hk⟩
      simp only [Tree.stem.injEq,Tree.fork.injEq] at hi
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hi
      exact ⟨⟨rfl,rfl,rfl⟩,hk⟩

theorem r14TilingSearchB_iff (S G d kN B x : Tree) :
    r14TilingSearchB S G d kN (.fork B x) = true ↔
      r14TilingPrv S G d (gpwVal kN) B x := by
  constructor
  · intro h
    obtain ⟨t,ht,ha⟩ := List.any_eq_true.1 h
    obtain ⟨jN,hj,hk⟩ := (r14TilingAcc_iff _ _ _ _ _ _ _).1 ha
    exact ⟨t,jN,hj,hk⟩
  · rintro ⟨t,jN,hj,hk⟩
    exact List.any_eq_true.2 ⟨t,(gsc14SizedAll_mem _ _).2 hk,
      (r14TilingAcc_iff _ _ _ _ _ _ _).2 ⟨jN,hj,hk⟩⟩

theorem r14TilingSeed_sound {G B x p : Tree}
    (h : r14TilingSeedB G B x p = true) :
    ∃ r, Tree.Eval B x r ∧ Tree.Eval G r Tree.tt := by
  obtain ⟨c,hc,hk⟩ := gpwAccB_iff.1 h
  exact (gtiSafe_true (P := gtiS1)).1 (gtiS1.sound ⟨p,c,hc,hk⟩)

theorem r14TilingSeed_exists {G B x r : Tree}
    (hb : Tree.Eval B x r) (hg : Tree.Eval G r Tree.tt) :
    ∃ p, r14TilingSeedB G B x p = true := by
  obtain ⟨n,hn⟩ := (gfbComp_eval hb hg).cost
  obtain ⟨p,c,hc,hk⟩ := gpwPrv_run (Ax := gpbAx) hn
  refine ⟨p,gpwAccB_iff.2 ⟨c,hc,?_⟩⟩
  rw [gpwSizeB_val,← gpwR_size hc rfl]
  exact Nat.le_refl _

end Gat
end TreeCalculus

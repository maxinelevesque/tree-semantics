/-
# Runtime adoption chains and exact full-certificate capacity

**`r14RuntimeChain_actions`** constructs every finite chain and proves that
all of its closed agents actually search successfully, adopt their exact
children and inherit the seed result. **`r14RuntimeChain_capacity`** is the
exact `Cseed+n≤K` equivalence for canonical accepted streams.
**`r14RuntimeGrammar_upper`** bounds every accepted production of this
previous-slot grammar; **`r14RuntimeExpanded_size`** separately bounds the
expanded endpoint, including every reconstructed budget numeral.

Not proved here. These are finite closed calls under the new checker, not
persistent agents or an improvement to unchanged old `gtiAg`. The endpoint
bound is deliberately coarse and quadratic; no runtime bound follows from
its certificate capacity statement.
-/
import TreeCalculus.GatRuntimeTilingRuntime

namespace TreeCalculus
namespace Gat

/-- Binary budget derived from the full serialized prefix and stream position. -/
def r14RuntimeGrade (seed : Tree) : Nat → Tree
  | 0 => gpwSizeB seed
  | n+1 => gpwInc (r14RuntimeGrade seed n)

@[simp] theorem r14RuntimeGrade_val (seed : Tree) (n : Nat) :
    gpwVal (r14RuntimeGrade seed n) = seed.size+n := by
  induction n with
  | zero => simp [r14RuntimeGrade,gpwSizeB_val]
  | succ n ih => simp only [r14RuntimeGrade,gpwInc_val,ih]; omega

/-- The reconstructed grade equals the size algorithm's output literally. -/
theorem r14RuntimeGrade_eq (seed : Tree) (n : Nat) :
    r14RuntimeGrade seed n = gpwSizeB (r14TilingCert seed n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [r14RuntimeGrade,r14TilingCert,gpwSizeB,ih]

theorem r14RuntimeGrade_size (seed : Tree) (n : Nat) :
    (r14RuntimeGrade seed n).size ≤ 2*(seed.size+n)+1 := by
  rw [r14RuntimeGrade_eq]
  simpa only [r14TilingCert_size] using gsc14SizeB_size (r14TilingCert seed n)

/-- Each step's cached endpoint is the actual final agent and literal child call. -/
def r14RuntimeEndpoint (G d seed B x : Tree) : Nat → Tree × Tree
  | 0 => (B,x)
  | n+1 => (r14TilingAg G d (r14RuntimeGrade seed n),
      .fork (r14RuntimeEndpoint G d seed B x n).1 (r14RuntimeEndpoint G d seed B x n).2)

/-- Constructor induction discharges every predecessor acceptance. -/
theorem r14RuntimeChain_checked {G d B x p : Tree}
    (hs : r14TilingSeedB G B x p = true) (n : Nat) :
    r14TilingChk r14TilingSearchT d (r14TilingCert (r14TilingSeed G B x p) n) =
      r14TilingState (r14RuntimeGrade (r14TilingSeed G B x p) n) G
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2 := by
  induction n with
  | zero => simp [r14TilingCert,r14RuntimeGrade,r14RuntimeEndpoint,r14TilingChk,
      r14TilingSeedOut,r14TilingSeed,hs]
  | succ n ih =>
    simp only [r14TilingCert,r14TilingChk,ih,r14TilingState,r14TilingNext,
      r14RuntimeGrade,r14RuntimeEndpoint,r14TilingAg]

/-- Each prefix itself witnesses the next parent's bounded search query. -/
theorem r14RuntimeChain_licence {G d B x p : Tree}
    (hs : r14TilingSeedB G B x p = true) (n : Nat) :
    r14TilingPrv r14TilingSearchT G d
      (gpwVal (r14RuntimeGrade (r14TilingSeed G B x p) n))
      (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1
      (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2 := by
  refine ⟨r14TilingCert (r14TilingSeed G B x p) n,_,r14RuntimeChain_checked hs n,?_⟩
  rw [r14TilingCert_size,r14RuntimeGrade_val]
  exact Nat.le_refl _

/-- Actual successful compiled searches, with no licensing hypothesis. -/
theorem r14RuntimeChain_search {G d B x p : Tree}
    (hs : r14TilingSeedB G B x p = true) (n : Nat) :
    Tree.Eval r14TilingSearchT
      (r14TilingQuery G d (r14RuntimeGrade (r14TilingSeed G B x p) n)
        (.fork (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1
          (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2)) Tree.tt :=
  (r14TilingSearchT_spec _ _ _ _ _).2 (r14RuntimeChain_licence hs n)

/-- Every actual parent adopts and returns the very same seed result. -/
theorem r14RuntimeChain_run {G d B x p r : Tree}
    (hs : r14TilingSeedB G B x p = true) (hr : Tree.Eval B x r) (n : Nat) :
    Tree.Eval (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1
      (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2 r := by
  induction n with
  | zero => exact hr
  | succ n ih => exact r14TilingAg_acc (r14RuntimeChain_licence hs n) ih

/-- All states are safe and every hop has an actual successful search and call. -/
theorem r14RuntimeChain_actions {G d B x p : Tree}
    (hs : r14TilingSeedB G B x p = true) (n : Nat) :
    ∃ r, Tree.Eval G r Tree.tt ∧ ∀ i, i≤n →
      Tree.Eval (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x i).1
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x i).2 r ∧
      Tree.Eval r14TilingSearchT
        (r14TilingQuery G d (r14RuntimeGrade (r14TilingSeed G B x p) i)
          (.fork (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x i).1
            (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x i).2)) Tree.tt := by
  obtain ⟨r,hr,hg⟩ := r14TilingSeed_sound hs
  exact ⟨r,hg,fun i _ => ⟨r14RuntimeChain_run hs hr i,r14RuntimeChain_search hs i⟩⟩

/-- Exact canonical capacity charges all framing, goal, seed program/input and proof. -/
theorem r14RuntimeChain_capacity {G d B x p : Tree}
    (hs : r14TilingSeedB G B x p = true) (K n : Nat) :
    (∃ jN, r14TilingChk r14TilingSearchT d (r14TilingCert (r14TilingSeed G B x p) n) =
      r14TilingState jN G
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2 ∧
      (r14TilingCert (r14TilingSeed G B x p) n).size ≤ K) ↔
      G.size+B.size+x.size+p.size+3+n≤K := by
  constructor
  · rintro ⟨_,_,hk⟩
    simpa only [r14TilingCert_size,r14TilingSeed_size] using hk
  · intro hk
    exact ⟨_,r14RuntimeChain_checked hs n,by
      simpa only [r14TilingCert_size,r14TilingSeed_size] using hk⟩

/-- Leading previous-slot instructions, with no alternative reference production. -/
def r14RuntimeDepth : Tree → Nat
  | .stem t => r14RuntimeDepth t+1
  | _ => 0

def r14RuntimeOrigin : Tree → Tree
  | .stem t => r14RuntimeOrigin t
  | t => t

/-- Unique production decomposition is independent of checker acceptance. -/
theorem r14RuntimeDecompose (t : Tree) :
    t = r14TilingCert (r14RuntimeOrigin t) (r14RuntimeDepth t) := by
  induction t with
  | leaf => rfl
  | fork a b ia ib => rfl
  | stem t ih => simpa only [r14RuntimeOrigin,r14RuntimeDepth,r14TilingCert] using congrArg Tree.stem ih

/-- Every accepted seed production has at least its four payload nodes and three forks. -/
theorem r14RuntimeGrammar_min (d t : Tree) : ∀ jN G B x,
    r14TilingChk r14TilingSearchT d t = r14TilingState jN G B x →
      7+r14RuntimeDepth t ≤ t.size := by
  induction t with
  | leaf => intro jN G B x h; cases h
  | stem t ih =>
    intro jN G B x h
    rcases r14TilingChk_shape r14TilingSearchT d t with he | ⟨iN,H,A,y,he⟩
    · simp [r14TilingChk,he,r14TilingNext,r14TilingState] at h
    · have hi := ih _ _ _ _ he
      simp only [r14RuntimeDepth,Tree.size]
      omega
  | fork a b ia ib =>
    intro jN G B x h
    rcases b with _ | _ | ⟨A,_ | _ | ⟨y,p⟩⟩
    all_goals first
      | cases h
      | (have ha := gsc14Size_pos a
         have hA := gsc14Size_pos A
         have hy := gsc14Size_pos y
         have hp := gsc14Size_pos p
         simp only [Tree.size,r14RuntimeDepth]
         omega)

/-- Necessary upper bound for every accepted stream, not only constructed streams. -/
theorem r14RuntimeGrammar_upper {d t jN G B x : Tree} {K : Nat}
    (hc : r14TilingChk r14TilingSearchT d t = r14TilingState jN G B x)
    (hk : t.size≤K) : 7+r14RuntimeDepth t≤K :=
  Nat.le_trans (r14RuntimeGrammar_min d t _ _ _ _ hc) hk

/-- At a fixed full seed, every production has exactly the canonical cost. -/
theorem r14RuntimeGrammar_fixedSeed {t seed : Tree} {K n : Nat}
    (ho : r14RuntimeOrigin t=seed) (hn : r14RuntimeDepth t=n) :
    t.size≤K ↔ seed.size+n≤K := by
  have he := r14RuntimeDecompose t
  rw [ho,hn] at he
  rw [he,r14TilingCert_size]

/-- Exact syntax size of the new agent; the reconstructed numeral is charged. -/
theorem r14TilingAgOf_size (S G d kN : Tree) :
    (r14TilingAgOf S G d kN).size = S.size+G.size+2*d.size+kN.size+
      4*gtiI.size+Tree.fstT.size+Tree.sndT.size+44 := by
  simp only [r14TilingAgOf,r14TilingQ,r14TilingPairT,gfbComp,gtiSel,Tree.size]
  omega

def r14RuntimeAgentConstant (G d : Tree) : Nat :=
  r14TilingSearchT.size+G.size+2*d.size+4*gtiI.size+Tree.fstT.size+Tree.sndT.size+44

/-- A separate expanded-state bound; it makes no storage or runtime identification. -/
theorem r14RuntimeExpanded_size (G d seed B x : Tree) (n : Nat) :
    (r14RuntimeEndpoint G d seed B x n).1.size+
      (r14RuntimeEndpoint G d seed B x n).2.size+1 ≤
      B.size+x.size+1+n*(r14RuntimeAgentConstant G d+2*(seed.size+n)+2) := by
  induction n with
  | zero => simp only [r14RuntimeEndpoint]; omega
  | succ n ih =>
    have hg := r14RuntimeGrade_size seed n
    have ha := r14TilingAgOf_size r14TilingSearchT G d (r14RuntimeGrade seed n)
    change (r14TilingAg G d (r14RuntimeGrade seed n)).size+
      (Tree.fork (r14RuntimeEndpoint G d seed B x n).1
        (r14RuntimeEndpoint G d seed B x n).2).size+1 ≤ _
    unfold r14TilingAg
    rw [ha]
    have hm := Nat.mul_le_mul_left n (show
      r14RuntimeAgentConstant G d+2*(seed.size+n)+2 ≤
        r14RuntimeAgentConstant G d+2*(seed.size+(n+1))+2 by omega)
    simp only [Tree.size,r14RuntimeAgentConstant,Nat.succ_mul] at *
    omega

end Gat
end TreeCalculus

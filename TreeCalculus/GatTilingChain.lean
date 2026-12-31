/-
# Long chains in one system: licence costs double per hop, so chains of length logarithmic in the top budget are achievable

A chain of tiling agents of one design and one system (level `[]` of any
scheme `P`), with budgets `k₀ < k₁ < … < kₙ`: the bottom agent `A₀` is handed
`z₀` (for instance a bad proposal, which it refuses), and each `Aᵢ₊₁` is
handed `△ Aᵢ zᵢ`. Each hand-off is licensed by a proof *of the system* that
the successor is safe on its input. The bottom is given as a hypothesis: a
closed proof, of cost `c₀`, of the bottom agent's run `A₀ z₀ ⇓ r` with
`G r ⇓ tt` (for `S₁⁺`, `gtiTrustCR` gives it from priced self-trust, at cost
about `8520 k₀`; in a tower the extra level gives it).

**Every hop is licensed** (`gtiChainCert`, `gtiChain_lic`). With the costs
`gtiCp` (of the licence of a chain's top agent) and `gtiCc` (of its certified
run) defined by recursion on the chain, if each budget covers the licence of
its successor (`gtiCOK`: `kᵢ₊₁ ≥ gtiCp (lower chain)`), then the system proves
the safety of each `Aᵢ` on its input within `kᵢ₊₁`, so each agent adopts its
successor and **every agent of the chain answers `r`**, which is in `G`
(`gtiChain_eval`). An adoption is certified by reproducing the child's proof,
boxing it (necessitation) and reading the child's search off the box (R1),
next to the certified run of the grandchild: that run occurs twice, so

  `gtiCp (k :: ks) ≤ 2 · gtiCp ks + 540 · sizes + nr + 291500`   (`gtiCp_double`).

**The greedy chain and its length** (`gtiGreedy`, `gtiGreedy_ok`,
`gtiGreedy_top`). Choosing each budget equal to the licence it must find gives
a licensed chain of every length `n`, whose top budget is at most

  `2ⁿ · (gtiCp [] + 2α + β)`,   `α = 600 (s + 1)`, `β = 600 (s + |z₀| + |r| + |G|) + nr + 300000`,

where `s` bounds the size of every agent of the chain. For agents of budget at
most `K`, `s = |A₀ at budget 0| + B K` works (`gtiAg_size_k`, logarithmic in
`K`). So **from a top budget `K` a licensed chain of length `n` exists as soon
as `2ⁿ · (gtiCp [] + 2α + β) ≤ K`**: an achievable length is
`log₂ K − log₂ (c₀ + O(log K))` up to constants (`gtiChain_length`); this is a
sufficient condition, not an upper bound on licensed chains. With `S₁⁺` at the bottom
(`gtiSP_chain`), `c₀ ≈ 8520 k₀`.

* `gtiCTop`, `gtiCIn`, `gtiCp`, `gtiCc`, `gtiCOK`
* **`gtiChainCert`**, **`gtiChain_lic`**, **`gtiChain_eval`**   every hop licensed, every answer `r`
* **`gtiCp_double`**, `gtiGreedy`, **`gtiGreedy_ok`**, `gtiE`, **`gtiGreedy_top`**, `gtiAg_size_k`,
  `gtiAg_size_le`, `gtiCIn_size`, **`gtiChain_length`**   budgets and length
* **`gtiSP_chain`**   with item K's `S₁⁺`, from a refusing bottom agent

Not proved here. The length is a lower bound on what is achievable with this
proof strategy, not an upper bound on licensed chains: nothing shows that a
licence needs about twice the budget of the child (the doubling is the
repeated certified run, which a proof system with sharing would avoid). The
only matching impossibility is for the hop that certifies a *refusal*
(`gtiObst`: about half the child's budget). Safety is for the given chain
input; each agent is applied once. The constants are upper bounds from
`omega`, not optimal.
-/
import TreeCalculus.GatTilingTrust

namespace TreeCalculus
namespace Gat

variable {P : GtiSch}

/-! ## The chain -/

/-- The top agent of a chain with upper budgets `ks` (top first) above `k₀`. -/
def gtiCTop (P : GtiSch) (G d : Tree) (k₀ : Nat) : List Nat → Tree
  | [] => gtiAg P G d [] k₀
  | k :: _ => gtiAg P G d [] k

/-- The top agent's input. -/
def gtiCIn (P : GtiSch) (G d z₀ : Tree) (k₀ : Nat) : List Nat → Tree
  | [] => z₀
  | _ :: ks => .fork (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks)

/-- The cost of the certified run of the chain's top agent. -/
def gtiCc (P : GtiSch) (G d z₀ r : Tree) (k₀ c₀ nr : Nat) : List Nat → Nat
  | [] => c₀
  | k :: ks =>
    (gtiCc P G d z₀ r k₀ c₀ nr ks + nr
        + 40 * (G.size + (gtiCTop P G d k₀ ks).size + (gtiCIn P G d z₀ k₀ ks).size + r.size) + 41500)
      + gtiCc P G d z₀ r k₀ c₀ nr ks
      + 500 * ((gtiCTop P G d k₀ (k :: ks)).size + (gtiCIn P G d z₀ k₀ (k :: ks)).size + r.size
        + G.size) + 250000

/-- The cost of the licence of the chain's top agent (the claim its parent must find). -/
def gtiCp (P : GtiSch) (G d z₀ r : Tree) (k₀ c₀ nr : Nat) (ks : List Nat) : Nat :=
  gtiCc P G d z₀ r k₀ c₀ nr ks + nr
    + 40 * (G.size + (gtiCTop P G d k₀ ks).size + (gtiCIn P G d z₀ k₀ ks).size + r.size) + 41500

/-- **The budgets suffice**: each budget covers the licence of its successor. -/
def gtiCOK (P : GtiSch) (G d z₀ r : Tree) (k₀ c₀ nr : Nat) : List Nat → Prop
  | [] => True
  | k :: ks => gtiCp P G d z₀ r k₀ c₀ nr ks ≤ k ∧ gtiCOK P G d z₀ r k₀ c₀ nr ks

/-! ## Every hop is licensed -/

/-- The licence of the top agent, from its certified run. -/
theorem gtiChain_lic0 {G d z₀ r : Tree} {k₀ c₀ nr : Nat} (ks : List Nat)
    (hr : Tree.EvalC G r Tree.tt nr)
    (hc : gpwPrv P.Ax (gtiCc P G d z₀ r k₀ c₀ nr ks) (gpwEv (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks) r)) :
    gtiPrv P [] (gtiCp P G d z₀ r k₀ c₀ nr ks)
      (gtiSafe G (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks)) := by
  have u := gtiCompH (gpbW_prv gtiTop hc) hr
  have e := gpwPrv_mp u gtiTop_prv
  unfold gtiPrv
  refine gpwPrv_mono ?_ e
  unfold gtiCp
  simp only [gtiTop, gpwImp, gpwEv, Tree.size, Tree.tt]
  omega

/-- **The certified run of every chain whose budgets suffice**: the system
proves, closed, that the top agent answers `r` on its input. -/
theorem gtiChainCert {G d z₀ r : Tree} {k₀ c₀ nr : Nat} (hr : Tree.EvalC G r Tree.tt nr)
    (hbase : gpwPrv P.Ax c₀ (gpwEv (gtiAg P G d [] k₀) z₀ r)) :
    ∀ ks, gtiCOK P G d z₀ r k₀ c₀ nr ks →
      gpwPrv P.Ax (gtiCc P G d z₀ r k₀ c₀ nr ks) (gpwEv (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks) r)
  | [], _ => hbase
  | k :: ks, ⟨hk, hok⟩ => by
    have ih := gtiChainCert hr hbase ks hok
    have L := gtiChain_lic0 ks hr ih
    have n := gpwPrv_nec L hk
    have r1 : gpwPrv P.Ax _ (gpwImp (gpwBx k (gtiWrap [] (gtiSafe G (gtiCTop P G d k₀ ks)
        (gtiCIn P G d z₀ k₀ ks))))
        (gpwEv gpwSearchT (gtiQuery P G [] k (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks)) Tree.tt)) :=
      P.r1 (gpwN k) _
    have st := gpwPrv_mp r1 n
    have t := gtiAgH_tt (d := d) (gpbW_prv gtiTop st) (gpbW_prv gtiTop ih)
    have e := gpwPrv_mp t gtiTop_prv
    have hA := gtiAg_size P G d [] k
    have hQs := gtiQ_size_ge P G [] k
    have hq := gtiQuery_size P G [] k (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks)
    refine gpwPrv_mono ?_ e
    show _ ≤ gtiCc P G d z₀ r k₀ c₀ nr (k :: ks)
    unfold gtiCp
    simp only [gtiCc, gtiCTop, gtiCIn, gtiWrap, gtiTop, gtiSafe, gfbComp, gpwImp, gpwEv, Tree.size,
      Tree.tt] at hq ⊢
    omega

/-- **Every hop of the chain is licensed**: the agent with budget `k` proves
within `k` that its successor (the top of `ks`) is safe on its input. -/
theorem gtiChain_lic {G d z₀ r : Tree} {k₀ c₀ nr : Nat} (hr : Tree.EvalC G r Tree.tt nr)
    (hbase : gpwPrv P.Ax c₀ (gpwEv (gtiAg P G d [] k₀) z₀ r)) (k : Nat) (ks : List Nat)
    (hok : gtiCOK P G d z₀ r k₀ c₀ nr (k :: ks)) :
    gtiPrv P [] k (gtiSafe G (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks)) :=
  gtiPrv_mono hok.1 (gtiChain_lic0 ks hr (gtiChainCert hr hbase ks hok.2))

/-- **Every agent of the chain answers `r`**, which is in `G`. -/
theorem gtiChain_eval {G d z₀ r : Tree} {k₀ c₀ nr : Nat} (hr : Tree.EvalC G r Tree.tt nr)
    (hbase : gpwPrv P.Ax c₀ (gpwEv (gtiAg P G d [] k₀) z₀ r)) (ks : List Nat)
    (hok : gtiCOK P G d z₀ r k₀ c₀ nr ks) :
    Tree.Eval (gtiCTop P G d k₀ ks) (gtiCIn P G d z₀ k₀ ks) r ∧ Tree.Eval G r Tree.tt :=
  ⟨gtiEv_true.1 (P.sound (gtiChainCert hr hbase ks hok)), hr.eval⟩

/-! ## Budgets and length -/

/-- **The licence cost at most doubles per hop**, plus sizes. -/
theorem gtiCp_double {G d z₀ r : Tree} {k₀ c₀ nr : Nat} (k : Nat) (ks : List Nat) :
    gtiCp P G d z₀ r k₀ c₀ nr (k :: ks) ≤ 2 * gtiCp P G d z₀ r k₀ c₀ nr ks
      + 540 * ((gtiAg P G d [] k).size + (gtiCIn P G d z₀ k₀ (k :: ks)).size + r.size + G.size)
      + nr + 291500 := by
  unfold gtiCp
  simp only [gtiCc, gtiCTop]
  omega

/-- **The greedy chain**: each budget is exactly the licence it must find. -/
def gtiGreedy (P : GtiSch) (G d z₀ r : Tree) (k₀ c₀ nr : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => gtiCp P G d z₀ r k₀ c₀ nr (gtiGreedy P G d z₀ r k₀ c₀ nr n)
      :: gtiGreedy P G d z₀ r k₀ c₀ nr n

theorem gtiGreedy_ok (G d z₀ r : Tree) (k₀ c₀ nr : Nat) :
    ∀ n, gtiCOK P G d z₀ r k₀ c₀ nr (gtiGreedy P G d z₀ r k₀ c₀ nr n)
  | 0 => trivial
  | n + 1 => ⟨Nat.le_refl _, gtiGreedy_ok G d z₀ r k₀ c₀ nr n⟩

/-- The size of the agent with budget `k` grows only through its numeral. -/
theorem gtiAg_size_k (P : GtiSch) (G d : Tree) (Hs : List Tree) (k : Nat) :
    (gtiAg P G d Hs k).size + (gpwN 0).size = (gtiAg P G d Hs 0).size + (gpwN k).size := by
  simp only [gtiAg, gtiX, gtiC, gtiQ, gtiQB, gpvMkF, gfbComp, Tree.Expr.lam, Tree.size]
  omega

/-- Every agent of budget at most `K` has size at most `|A at budget 0| + B K`. -/
theorem gtiAg_size_le (P : GtiSch) (G d : Tree) (Hs : List Tree) {k K : Nat} (h : k ≤ K) :
    (gtiAg P G d Hs k).size ≤ (gtiAg P G d Hs 0).size + gpwB K := by
  have e := gtiAg_size_k P G d Hs k
  have b1 := gpwN_size k
  have b2 := gpwB_mono h
  omega

/-- The input of a chain grows by at most `s + 1` per agent, if every agent has
size at most `s`. -/
theorem gtiCIn_size {G d z₀ : Tree} {k₀ s : Nat} (hs0 : (gtiAg P G d [] k₀).size ≤ s) :
    ∀ ks : List Nat, (∀ k, k ∈ ks → (gtiAg P G d [] k).size ≤ s) →
      (gtiCIn P G d z₀ k₀ ks).size ≤ z₀.size + ks.length * (s + 1)
  | [], _ => by simp [gtiCIn]
  | k :: ks, h => by
    have ih := gtiCIn_size (z₀ := z₀) hs0 ks (fun k' hk' => h k' (List.Mem.tail _ hk'))
    have htop : (gtiCTop P G d k₀ ks).size ≤ s := by
      cases ks with
      | nil => exact hs0
      | cons k' _ => exact h k' (List.Mem.tail _ (List.Mem.head _))
    simp only [gtiCIn, Tree.size, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem gtiGreedy_len (G d z₀ r : Tree) (k₀ c₀ nr : Nat) :
    ∀ m, (gtiGreedy P G d z₀ r k₀ c₀ nr m).length = m
  | 0 => rfl
  | m + 1 => by simp only [gtiGreedy, List.length_cons, gtiGreedy_len G d z₀ r k₀ c₀ nr m]

/-- The base cost of the chain-length bound, for agents of size at most `s`. -/
def gtiE (P : GtiSch) (G d z₀ r : Tree) (k₀ c₀ nr s : Nat) : Nat :=
  gtiCp P G d z₀ r k₀ c₀ nr [] + 1200 * (s + 1) + (600 * (s + z₀.size + r.size + G.size) + nr + 300000)

theorem gtiArith2 {q p U X5 X6 T5 T6 T12 W5 W6 nr Y c1 c2 : Nat} (hc : c1 ≤ c2)
    (hd : q ≤ 2 * p + U + nr + c1) (h1 : U ≤ X5 + T5 + W5)
    (e1 : X5 ≤ X6) (e2 : T5 ≤ T6) (e3 : W5 ≤ W6) (e4 : T12 = T6 + T6)
    (ih : p + X6 + T12 + (W6 + nr + c2) ≤ Y) :
    q + (X6 + T6) + T12 + (W6 + nr + c2) ≤ 2 * Y := by
  omega

theorem gtiArith {q p a i Y X s z r g nr : Nat}
    (hd : q ≤ 2 * p + 540 * (a + i + r + g) + nr + 291500)
    (ih : p + 600 * X + 1200 * (s + 1) + (600 * (s + z + r + g) + nr + 300000) ≤ Y)
    (hA : a ≤ s) (hin : i ≤ z + (X + (s + 1))) :
    q + 600 * (X + (s + 1)) + 1200 * (s + 1) + (600 * (s + z + r + g) + nr + 300000) ≤ 2 * Y := by
  have h0 : a + i + r + g ≤ X + (s + 1) + (s + z + r + g) := by omega
  have h1 : 540 * (a + i + r + g) ≤ 540 * (X + (s + 1) + (s + z + r + g)) :=
    Nat.mul_le_mul_left 540 h0
  generalize a + i + r + g = u at hd h1
  generalize s + z + r + g = w at ih h1 ⊢
  generalize s + 1 = t at ih h1 ⊢
  simp only [Nat.mul_add] at hd h1 ih ⊢
  have e1 : 540 * X ≤ 600 * X := Nat.mul_le_mul_right X (by decide)
  have e2 : 540 * t ≤ 600 * t := Nat.mul_le_mul_right t (by decide)
  have e3 : 540 * w ≤ 600 * w := Nat.mul_le_mul_right w (by decide)
  have e4 : 1200 * t = 600 * t + 600 * t := by omega
  exact gtiArith2 (by decide : 291500 ≤ 300000) hd h1 e1 e2 e3 e4 ih

/-- **The greedy chain's top budget is at most `2ⁿ · gtiE`**, when every agent
of the chain has size at most `s`. -/
theorem gtiGreedy_top {G d z₀ r : Tree} {k₀ c₀ nr s : Nat}
    (hs0 : (gtiAg P G d [] k₀).size ≤ s) :
    ∀ n, (∀ k, k ∈ gtiGreedy P G d z₀ r k₀ c₀ nr n → (gtiAg P G d [] k).size ≤ s) →
      gtiCp P G d z₀ r k₀ c₀ nr (gtiGreedy P G d z₀ r k₀ c₀ nr n) + 600 * (n * (s + 1))
        + 1200 * (s + 1) + (600 * (s + z₀.size + r.size + G.size) + nr + 300000)
      ≤ 2 ^ n * gtiE P G d z₀ r k₀ c₀ nr s
  | 0, _ => by
    simp only [gtiGreedy, gtiE, Nat.pow_zero, Nat.one_mul, Nat.zero_mul, Nat.mul_zero]
    omega
  | n + 1, hs => by
    have ih := gtiGreedy_top hs0 n (fun k hk => hs k (List.Mem.tail _ hk))
    have hd := gtiCp_double (P := P) (G := G) (d := d) (z₀ := z₀) (r := r) (k₀ := k₀) (c₀ := c₀)
      (nr := nr) (gtiCp P G d z₀ r k₀ c₀ nr (gtiGreedy P G d z₀ r k₀ c₀ nr n))
      (gtiGreedy P G d z₀ r k₀ c₀ nr n)
    have hA := hs _ (List.Mem.head _)
    have hin := gtiCIn_size (z₀ := z₀) hs0 (gtiGreedy P G d z₀ r k₀ c₀ nr (n + 1)) hs
    rw [gtiGreedy_len] at hin
    have hX : (n + 1) * (s + 1) = n * (s + 1) + (s + 1) := Nat.succ_mul n (s + 1)
    have e2 : 2 ^ (n + 1) * gtiE P G d z₀ r k₀ c₀ nr s = 2 * (2 ^ n * gtiE P G d z₀ r k₀ c₀ nr s) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    rw [e2]
    simp only [gtiGreedy] at hin hA ⊢
    rw [hX] at hin ⊢
    exact gtiArith hd ih hA hin

/-- **Chain length from the top budget.** If every agent of budget at most `K`
has size at most `s`, `k₀ ≤ K`, and `2ⁿ · gtiE … ≤ K`, then the greedy chain
of length `n` has adequate budgets (`gtiCOK`: each budget pays for the licence
it must find) and its upper budgets are at most `K`; the licences themselves
follow from `gtiChainCert` given the safe-output run and the certified base
run (supplied concretely in `gtiSP_chain`). -/
theorem gtiChain_length {G d z₀ r : Tree} {k₀ c₀ nr s K n : Nat}
    (hs0 : (gtiAg P G d [] k₀).size ≤ s)
    (hsK : ∀ k, k ≤ K → (gtiAg P G d [] k).size ≤ s)
    (hK : 2 ^ n * gtiE P G d z₀ r k₀ c₀ nr s ≤ K) :
    gtiCOK P G d z₀ r k₀ c₀ nr (gtiGreedy P G d z₀ r k₀ c₀ nr n) ∧
      ∀ k, k ∈ gtiGreedy P G d z₀ r k₀ c₀ nr n → k ≤ K := by
  refine ⟨gtiGreedy_ok G d z₀ r k₀ c₀ nr n, ?_⟩
  have key : ∀ m, m ≤ n → ∀ k, k ∈ gtiGreedy P G d z₀ r k₀ c₀ nr m → k ≤ K := by
    intro m
    induction m with
    | zero => intro _ k hk; simp [gtiGreedy] at hk
    | succ m ihm =>
      intro hm k hk
      have ih := ihm (by omega)
      simp only [gtiGreedy, List.mem_cons] at hk
      rcases hk with e | e
      · subst e
        have top := gtiGreedy_top (z₀ := z₀) (r := r) (c₀ := c₀) (nr := nr) hs0 m
          (fun k' hk' => hsK k' (ih k' hk'))
        have hp : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        have hp2 := Nat.mul_le_mul_right (gtiE P G d z₀ r k₀ c₀ nr s) hp
        omega
      · exact ih k e
  exact key n (Nat.le_refl n)

/-! ## With item K's `S₁⁺` -/

/-- **A long chain in `S₁⁺`.** The bottom agent (budget `k₀`) refuses a bad
proposal, certified by priced self-trust (`gtiTrustCR`, at the price
`gbkTrusts`); above it, the greedy chain of length `n`. If `k₀ ≤ K` and
`2ⁿ · gtiE … ≤ K`, with sizes bounded by `|A at budget 0| + B K`, then every
hop is licensed, every budget is at most `K`, and the top agent answers `d`. -/
theorem gtiSP_chain {G d B x a : Tree} {k₀ nB nG nd K n : Nat}
    (hB : Tree.EvalC B x a nB) (hG : Tree.EvalC G a Tree.ff nG) (hd : Tree.EvalC G d Tree.tt nd)
    (hk₀ : k₀ ≤ K)
    (hK : 2 ^ n * gtiE gtiSP G d (.fork B x) d k₀
        (gtiTCc gtiSP G d B x k₀ (gbkC + 8520 * k₀) nB nG) nd
        ((gtiAg gtiSP G d [] 0).size + gpwB K) ≤ K) :
    let ks := gtiGreedy gtiSP G d (.fork B x) d k₀ (gtiTCc gtiSP G d B x k₀ (gbkC + 8520 * k₀) nB nG) nd n
    gtiCOK gtiSP G d (.fork B x) d k₀ (gtiTCc gtiSP G d B x k₀ (gbkC + 8520 * k₀) nB nG) nd ks ∧
      (∀ k, k ∈ ks → k ≤ K) ∧
      Tree.Eval (gtiCTop gtiSP G d k₀ ks) (gtiCIn gtiSP G d (.fork B x) k₀ ks) d := by
  intro ks
  have hbase := gtiTrustCR (d := d) gtiSP_trust
    (show gbkTrusts (gbkC + 8520 * k₀) k₀ from Nat.le_refl _) hB hG
  obtain ⟨hok, hle⟩ := gtiChain_length (n := n) (hs0 := gtiAg_size_le gtiSP G d [] hk₀)
    (fun k hk => gtiAg_size_le gtiSP G d [] hk) hK
  exact ⟨hok, hle, (gtiChain_eval hd hbase ks hok).1⟩

end Gat
end TreeCalculus

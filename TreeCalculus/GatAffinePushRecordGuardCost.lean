/-
UNCOMPILED N2 push-wave draft (SelectBridge review SB4/SB1, IG2: cost of the
guarded trees). No local Lean/lake was run; no remote check. Imports ONLY the
reviewed, targeted-compiled `GatAffinePushRecordSelectBridge` and
`GatAffinePushRecordPipeClosed` (and their reviewed closures); changes no prior
byte and no FO body. One new layer.

# Bounded runs of the frozen guarded pipeline and guarded wrapper

Same frozen programs and trees: F4–F26 and F27–F33 in `garProg ++ r15APIVQ`, the
guard `r15APIVGuardPipe`, the guarded wrapper `r15APIVGuardSolveCheck`, the
original solver `r15APSolver` and the original verifier `r15APVerifier`.

Derived here (nothing assumed about intermediate sizes or endpoints):
* the merge invariant (`r15APCG_merge`): an actual successful merge of two lists
  sorted from `lo` is sorted from `lo` and contains only records of its inputs;
  hence a well-formed state list (`r15APCGOk`: sorted from key 0, keys `< m`,
  endpoints `< n`) stays well-formed through every actual receive, and its
  serialized size is `≤ r15APCGH n m = 1 + m (m + 2n + 8)` (`r15APCG_okSize`);
* weighted actual runs on well-formed snapshots for ANY round count `K`
  (`r15APCGRecvLog`, `r15APCGRound`, `r15APCGAllRound`, `r15APCGSched`), with
  every receive charged by the original receiver bound, every lookup and
  delivery by the original bounds, the per-peer status-log sizes and the history
  growth (`r15APRHistB`) bounded, and the selector by its original `r15APRSelB`;
* `r15APCGPipe`: on every well-formed raw input `x` and every row bound `D`, an
  actual F26 run of weight `≤ r15APCGPipeC x.n x.m x.K D`, classified as before;
* input size: `x.n, x.m, x.K < Tree.size x.encode` and every inbox row has
  length `≤ Tree.size x.encode` (`r15APCG_dims`, `r15APCG_rowLen`);
* `r15APCGGuard_accepted` / `_rejected` and `r15APCGGuardSolveCheck_accepted` /
  `_rejected`: for every tree `I`, the unique EvalC run of the guard / guarded
  wrapper has count `N32 + (closed polynomial in Tree.size I) + 18…`, where `N32`
  is the weight of the actual recognizer F32 run on `I`; on accepted `I` with
  `I = x.encode`, `x.WF`, the dimensions are `x.n, x.m` (SB1) and the solver and
  verifier parts are the original dimension-form bounds `r15APSTSolveB x.n x.m`
  and `r15APPCVerC x.n x.m` on the SAME decoded instance.

Remaining step (explicit, NOT proved here): a closed bound on `N32`, the weight
of the recognizer F27–F32 on every tree (accepted and rejected branches). Until
then the guarded totals are "`N32` + closed polynomial", not a closed polynomial.

Scope. EvalC counts are tree-calculus reduction-rule steps; the FO `gcRunC`
weight relates by `+ 18` at a closed entry; neither is an FO node count,
serialized size, allocation, space or physical cost. Loose bounds (no tightness);
unary numerals; `K` arbitrary (charged, not checked); inputs host-supplied and
unauthenticated; the decoded graph is whatever records pass the cover check (no
provenance); no event trace; `leaf` has a shared refusal meaning. The scheduler
lemma uses `Classical.axiomOfChoice` (per-round per-peer choice).
-/
import TreeCalculus.GatAffinePushRecordSelectBridge
import TreeCalculus.GatAffinePushRecordPipeClosed

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## The merge invariant and the held-list size invariant -/

/-- A well-formed held list: sorted from key 0, keys `< m`, endpoints `< n`. -/
abbrev r15APCGOk (n m : Nat) (L : List r15APRRec) : Prop :=
  r15APRSorted 0 L = true ∧ ∀ r ∈ L, r15APIVRecOk n m r

theorem r15APCG_merge (A : List r15APRRec) : ∀ (B C : List r15APRRec) (lo : Nat),
    r15APRSorted lo A = true → r15APRSorted lo B = true → r15APRMerge A B = some C →
    r15APRSorted lo C = true ∧ ∀ r ∈ C, r ∈ A ∨ r ∈ B := by
  induction A with
  | nil =>
    intro B C lo _ hB hm
    have e : B = C := Option.some.inj hm
    subst e
    exact ⟨hB, fun r hr => Or.inr hr⟩
  | cons a A ih =>
    intro B
    induction B with
    | nil =>
      intro C lo hA _ hm
      have e : a :: A = C := Option.some.inj ((r15APRMerge_nil_right (a :: A)).symm.trans hm)
      subst e
      exact ⟨hA, fun r hr => Or.inl hr⟩
    | cons b B ihB =>
      intro C lo hA hB hm
      have hA' : lo ≤ a.key ∧ r15APRSorted (a.key + 1) A = true := by
        simpa [r15APRSorted] using hA
      have hB' : lo ≤ b.key ∧ r15APRSorted (b.key + 1) B = true := by
        simpa [r15APRSorted] using hB
      rcases Nat.lt_trichotomy a.key b.key with hlt | heq | hgt
      · rw [r15APRMerge_lt a b A B hlt] at hm
        cases hm' : r15APRMerge A (b :: B) with
        | none =>
          rw [hm'] at hm
          simp at hm
        | some C' =>
          rw [hm'] at hm
          simp at hm
          subst hm
          have hBs : r15APRSorted (a.key + 1) (b :: B) = true := by
            simp [r15APRSorted, hB'.2]
            omega
          obtain ⟨hs, hmem⟩ := ih (b :: B) C' (a.key + 1) hA'.2 hBs hm'
          refine ⟨by simp [r15APRSorted, hA'.1, hs], ?_⟩
          intro r hr
          rcases List.mem_cons.1 hr with e | e
          · subst e
            exact Or.inl List.mem_cons_self
          · rcases hmem r e with h1 | h1
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h1
      · by_cases hab : a = b
        · rw [← hab] at hm
          rw [r15APRMerge_same a A B] at hm
          have hB2 : r15APRSorted (a.key + 1) B = true := by
            rw [heq]
            exact hB'.2
          cases hm' : r15APRMerge A B with
          | none =>
            rw [hm'] at hm
            simp at hm
          | some C' =>
            rw [hm'] at hm
            simp at hm
            subst hm
            obtain ⟨hs, hmem⟩ := ih B C' (a.key + 1) hA'.2 hB2 hm'
            refine ⟨by simp [r15APRSorted, hA'.1, hs], ?_⟩
            intro r hr
            rcases List.mem_cons.1 hr with e | e
            · subst e
              exact Or.inl List.mem_cons_self
            · rcases hmem r e with h1 | h1
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr (List.mem_cons_of_mem _ h1)
        · rw [r15APRMerge_conflict a b A B heq hab] at hm
          simp at hm
      · rw [r15APRMerge_gt a b A B hgt] at hm
        cases hm' : r15APRMerge (a :: A) B with
        | none =>
          rw [hm'] at hm
          simp at hm
        | some C'' =>
          rw [hm'] at hm
          simp at hm
          subst hm
          have hAs : r15APRSorted (b.key + 1) (a :: A) = true := by
            simp [r15APRSorted, hA'.2]
            omega
          obtain ⟨hs, hmem⟩ := ihB C'' (b.key + 1) hAs hB'.2 hm'
          refine ⟨by simp [r15APRSorted, hB'.1, hs], ?_⟩
          intro r hr
          rcases List.mem_cons.1 hr with e | e
          · subst e
            exact Or.inr List.mem_cons_self
          · rcases hmem r e with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem r15APCG_mergeOk {n m : Nat} {A B C : List r15APRRec} (hA : r15APCGOk n m A)
    (hB : r15APCGOk n m B) (h : r15APRMerge A B = some C) : r15APCGOk n m C := by
  obtain ⟨hs, hmem⟩ := r15APCG_merge A B C 0 hA.1 hB.1 h
  exact ⟨hs, fun r hr => (hmem r hr).elim (hA.2 r) (hB.2 r)⟩

theorem r15APCG_len (m : Nat) : ∀ (L : List r15APRRec) (lo : Nat), r15APRSorted lo L = true →
    (∀ r ∈ L, r.key < m) → L.length ≤ m - lo
  | [], _, _, _ => Nat.zero_le _
  | a :: L, lo, hs, hk => by
    have hs' : lo ≤ a.key ∧ r15APRSorted (a.key + 1) L = true := by
      simpa [r15APRSorted] using hs
    have ha := hk a List.mem_cons_self
    have ih := r15APCG_len m L (a.key + 1) hs'.2 (fun r h => hk r (List.mem_cons_of_mem _ h))
    rw [List.length_cons]
    omega

theorem r15APCG_listSize (W : Nat) : ∀ L : List r15APRRec,
    (∀ r ∈ L, Tree.size (r15APRCode r) + 1 ≤ W) → Tree.size (r15APRList L) ≤ L.length * W + 1
  | [], _ => by
    show 1 ≤ 0 * W + 1
    omega
  | a :: L, h => by
    have ha := h a List.mem_cons_self
    have ih := r15APCG_listSize W L (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have e : Tree.size (r15APRList (a :: L)) =
        Tree.size (r15APRCode a) + Tree.size (r15APRList L) + 1 := rfl
    have hm : (L.length + 1) * W = L.length * W + W := Nat.succ_mul _ _
    rw [e, List.length_cons]
    omega

def r15APCGW (n m : Nat) : Nat := m + 2 * n + 8

/-- The size bound of every well-formed held list. -/
def r15APCGH (n m : Nat) : Nat := 1 + m * r15APCGW n m

theorem r15APCG_code (n m : Nat) (r : r15APRRec) (h : r15APIVRecOk n m r) :
    Tree.size (r15APRCode r) + 1 ≤ r15APCGW n m := by
  have hc := r15APRSize_code r
  have hb : (if r.bit then 1 else 0) ≤ 1 := by split <;> omega
  have e : r15APCGW n m = m + 2 * n + 8 := rfl
  obtain ⟨h1, h2, h3⟩ := h
  omega

theorem r15APCG_okSize {n m : Nat} {L : List r15APRRec} (h : r15APCGOk n m L) :
    Tree.size (r15APRList L) ≤ r15APCGH n m := by
  have hl := r15APCG_len m L 0 h.1 (fun r hr => (h.2 r hr).1)
  have hs := r15APCG_listSize (r15APCGW n m) L (fun r hr => r15APCG_code n m r (h.2 r hr))
  have hm : L.length * r15APCGW n m ≤ m * r15APCGW n m := Nat.mul_le_mul_right _ (by omega)
  have e : r15APCGH n m = 1 + m * r15APCGW n m := rfl
  omega

theorem r15APCG_getD_or {α : Type} : ∀ (l : List α) (u : Nat) (d : α),
    l.getD u d ∈ l ∨ l.getD u d = d
  | [], _, _ => Or.inr rfl
  | _ :: _, 0, _ => Or.inl (by rw [List.getD_cons_zero]; exact List.mem_cons_self)
  | _ :: l, u + 1, d => by
    rw [List.getD_cons_succ]
    rcases r15APCG_getD_or l u d with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h

/-! ## Closed constants -/

/-- Per-message charge of one actual receive inside the history fold. -/
def r15APCGRecvX (n m : Nat) : Nat := 3000 * n + 27000 * r15APCGH n m + 9000

def r15APCGRoundC (n m D : Nat) : Nat :=
  2000 * n + D * (2000 * n + 8000) + D * r15APCGRecvX n m + 4000

def r15APCGAllC (n m D : Nat) : Nat := n * (r15APCGRoundC n m D + 4000) + 1000

def r15APCGSchedC (n m K D : Nat) : Nat := K * (r15APCGAllC n m D + 4000) + 2000

def r15APCGLogC (n D : Nat) : Nat := n * (5 * D + 2) + 1

def r15APCGHistC (n K D : Nat) : Nat :=
  K * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000

def r15APCGSelC (n m K D : Nat) : Nat :=
  r15APCGHistC n K D + 5000 * n + 9000 * (n * (n + r15APCGH n m + 2) + 1) + 2000 * (m + 1) + 6000

/-- The closed F26 bound on well-formed inputs. -/
def r15APCGPipeC (n m K D : Nat) : Nat := r15APCGSchedC n m K D + r15APCGSelC n m K D + 1000

/-! ## Weighted actual runs on well-formed snapshots -/

theorem r15APCGRecvLog (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m v : Nat) (hv : v < n)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < n) → ∀ Rv : List r15APRRec, r15APCGOk n m Rv →
    ∃ (R' : List r15APRRec) (lg : Tree) (k N : Nat),
      Tree.gcRunC (garProg ++ Q)
        [.fork (r15APRState v Rv) (r15APRTList (ws.map (fun w => r15APRMsg w v (L w))))]
        r15APRRecvLogF (.fork (r15APRState v R') lg) k N ∧
      r15APCGOk n m R' ∧ Tree.size lg ≤ 5 * ws.length + 1 ∧
      N ≤ ws.length * r15APCGRecvX n m + 1000
  | [], _, Rv, hRv => by
    obtain ⟨k, N, h, hN⟩ := r15APRRecvLog_nil Q (r15APRState v Rv)
    refine ⟨Rv, .leaf, k, N, h, hRv, ?_, ?_⟩
    · show 1 ≤ 5 * 0 + 1
      omega
    · simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      omega
  | w :: ws, hw, Rv, hRv => by
    have hwn : w < n := hw w List.mem_cons_self
    have hLw := hL w hwn
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRRecv_accepted Q HL.base v Rv (Tree.num w) (L w) hLw.1
    have hS1 := r15APCG_okSize hLw
    have hS2 := r15APCG_okSize hRv
    obtain ⟨st, Rv', hout, hRv', hst⟩ : ∃ (st : Tree) (Rv' : List r15APRRec),
        r15APRRecvOut v Rv (r15APRMerge Rv (L w)) = .fork st (r15APRState v Rv') ∧
        r15APCGOk n m Rv' ∧ Tree.size st ≤ 4 := by
      cases hm : r15APRMerge Rv (L w) with
      | none => exact ⟨Tree.num 3, Rv, rfl, hRv, by decide⟩
      | some R'' => exact ⟨Tree.num 1, R'', rfl, r15APCG_mergeOk hRv hLw hm, by decide⟩
    rw [hout] at h1
    have h1' : Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v Rv) (r15APRMsg w v (L w))]
        r15APRRecvF (.fork st (r15APRState v Rv')) k1 N1 := h1
    obtain ⟨R', lg, k2, N2, h2, hR', hlg, hN2⟩ :=
      r15APCGRecvLog Q HL n m v hv L hL ws (fun x hx => hw x (List.mem_cons_of_mem _ hx)) Rv' hRv'
    obtain ⟨k, N, h, hN⟩ := r15APRRecvLog_cons Q HL h1' h2
    have hX : r15APCGRecvX n m = 3000 * n + 27000 * r15APCGH n m + 9000 := rfl
    have hm : (ws.length + 1) * r15APCGRecvX n m =
        ws.length * r15APCGRecvX n m + r15APCGRecvX n m := Nat.succ_mul _ _
    have hsz : Tree.size (.fork st lg) = Tree.size st + Tree.size lg + 1 := rfl
    refine ⟨R', .fork st lg, k, N, h, hR', ?_, ?_⟩
    · rw [hsz, List.length_cons]
      omega
    · rw [List.length_cons]
      omega

theorem r15APCGRound (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m D : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) (v : Nat) (hv : v < n)
    (ws : List Nat) (hw : ∀ w ∈ ws, w < n) (hD : ws.length ≤ D) :
    ∃ (R' : List r15APRRec) (lg : Tree) (k N : Nat), Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num v))
        (r15APRTList (ws.map Tree.num))] r15APRRoundF (.fork (r15APRState v R') lg) k N ∧
      r15APCGOk n m R' ∧ Tree.size lg ≤ 5 * D + 1 ∧ N ≤ r15APCGRoundC n m D := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APRNth_run Q HL v
    (r15APRStates (fun u => r15APRState u (L u)) 0 n)
  rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRDeliver_run Q HL L n v ws hw
  obtain ⟨R', lg, k3, N3, h3, hR', hlg, hN3⟩ :=
    r15APCGRecvLog Q HL n m v hv L hL ws hw (L v) (hL v hv)
  obtain ⟨k, N, h, hN⟩ := r15APRRound_comp Q HL h1 h2 h3
  have m1 : ws.length * (2000 * n + 8000) ≤ D * (2000 * n + 8000) := Nat.mul_le_mul_right _ hD
  have m2 : ws.length * r15APCGRecvX n m ≤ D * r15APCGRecvX n m := Nat.mul_le_mul_right _ hD
  have e : r15APCGRoundC n m D =
      2000 * n + D * (2000 * n + 8000) + D * r15APCGRecvX n m + 4000 := rfl
  exact ⟨R', lg, k, N, h, hR', by omega, by omega⟩

theorem r15APCGRound_choice (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m D : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w))
    (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) (hD : ∀ v, (ins v).length ≤ D) :
    ∀ v, ∃ (R' : List r15APRRec) (lg : Tree), v < n →
      (∃ k N, Tree.gcRunC (garProg ++ Q)
        [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num v))
          (r15APRTList ((ins v).map Tree.num))] r15APRRoundF (.fork (r15APRState v R') lg) k N ∧
        N ≤ r15APCGRoundC n m D) ∧
      r15APCGOk n m R' ∧ Tree.size lg ≤ 5 * D + 1 := by
  intro v
  by_cases hv : v < n
  · obtain ⟨R', lg, k, N, h, hR', hlg, hN⟩ :=
      r15APCGRound Q HL n m D L hL v hv (ins v) (hins v) (hD v)
    exact ⟨R', lg, fun _ => ⟨⟨k, N, h, hN⟩, hR', hlg⟩⟩
  · exact ⟨[], .leaf, fun h => absurd h hv⟩

theorem r15APCGAllRound (Q : List Tree.FO) (HS : r15APRSHyp Q) (states : Tree)
    (ins : Nat → List Nat) (R' : Nat → List r15APRRec) (lg : Nat → Tree) (n m D : Nat)
    (hr : ∀ v, v < n → ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork states (Tree.num v)) (r15APRTList ((ins v).map Tree.num))] r15APRRoundF
      (.fork (r15APRState v (R' v)) (lg v)) k N ∧ N ≤ r15APCGRoundC n m D) :
    ∀ (cnt lo : Nat), lo + cnt ≤ n → ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork states (Tree.num lo)) (r15APRInboxes ins lo cnt)] r15APRAllRoundF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (R' u)) lo cnt))
        (r15APRTList (r15APRStates lg lo cnt))) k N ∧
      N ≤ cnt * (r15APCGRoundC n m D + 4000) + 1000
  | 0, lo, _ => by
    obtain ⟨k, N, h, hN⟩ := r15APRAllRound_nil Q (.fork states (Tree.num lo))
    exact ⟨k, N, h, Nat.le_trans hN (Nat.le_add_left 1000 _)⟩
  | cnt + 1, lo, hc => by
    obtain ⟨k1, N1, h1, hN1⟩ := hr lo (by omega)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APCGAllRound Q HS states ins R' lg n m D hr cnt (lo + 1) (by omega)
    obtain ⟨k, N, h, hN⟩ := r15APRAllRound_cons Q HS h1 h2
    have hm : (cnt + 1) * (r15APCGRoundC n m D + 4000) =
        cnt * (r15APCGRoundC n m D + 4000) + (r15APCGRoundC n m D + 4000) := Nat.succ_mul _ _
    exact ⟨k, N, h, by omega⟩

/-- **Weighted schedule on well-formed snapshots, any `K`**: well-formedness kept,
weight `≤ r15APCGSchedC`, history `HistB ≤ r15APCGHistC`. -/
theorem r15APCGSched (Q : List Tree.FO) (HS : r15APRSHyp Q) (n m D : Nat)
    (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) (hD : ∀ v, (ins v).length ≤ D) :
    ∀ (K : Nat) (L : Nat → List r15APRRec), (∀ w, w < n → r15APCGOk n m (L w)) →
    ∃ (L' : Nat → List r15APRRec) (hist : Tree) (k N : Nat),
      Tree.gcRunC (garProg ++ Q)
        [.fork (Tree.num K) (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n))
          (r15APRInboxes ins 0 n))] r15APRScheduleF
        (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L' u)) 0 n)) hist) k N ∧
      (∀ w, w < n → r15APCGOk n m (L' w)) ∧ N ≤ r15APCGSchedC n m K D ∧
      r15APRHistB (Tree.num n) hist ≤ r15APCGHistC n K D
  | 0, L, hL => by
    obtain ⟨k, N, h, hN⟩ := r15APRSched_zero Q
      (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (r15APRInboxes ins 0 n)
    have e1 : r15APCGSchedC n m 0 D = 0 * (r15APCGAllC n m D + 4000) + 2000 := rfl
    have e2 : r15APCGHistC n 0 D =
        0 * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000 := rfl
    have e3 : r15APRHistB (Tree.num n) .leaf = 2000 := rfl
    exact ⟨L, .leaf, k, N, h, hL, by omega, by omega⟩
  | K + 1, L, hL => by
    have hc := r15APCGRound_choice Q HS.base n m D L hL ins hins hD
    obtain ⟨R', hR'⟩ := Classical.axiomOfChoice hc
    obtain ⟨lg, hr⟩ := Classical.axiomOfChoice hR'
    obtain ⟨k1, N1, h1, hN1⟩ := r15APCGAllRound Q HS
      (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) ins R' lg n m D
      (fun v hv => (hr v hv).1) n 0 (by omega)
    have hOk : ∀ w, w < n → r15APCGOk n m (R' w) := fun w hw => (hr w hw).2.1
    obtain ⟨L'', hist, k2, N2, h2, hL'', hN2, hH⟩ := r15APCGSched Q HS n m D ins hins hD K R' hOk
    obtain ⟨k, N, h, hN⟩ := r15APRSched_succ Q HS h1 h2
    have hlgs : Tree.size (r15APRTList (r15APRStates lg 0 n)) ≤ n * (5 * D + 2) + 1 :=
      r15APPC_states lg (5 * D + 2) n (fun w hw => by have := (hr w hw).2.2; omega) n 0 (by omega)
    have eH : r15APRHistB (Tree.num n) (.fork (r15APRTList (r15APRStates lg 0 n)) hist) =
        3000 * Tree.size (Tree.num n) + 3000 * Tree.size (r15APRTList (r15APRStates lg 0 n)) +
          2000 + r15APRHistB (Tree.num n) hist := rfl
    have hnum := r15APRSize_num n
    have eL : r15APCGLogC n D = n * (5 * D + 2) + 1 := rfl
    have eHC : r15APCGHistC n (K + 1) D =
        (K + 1) * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000 := rfl
    have eHC' : r15APCGHistC n K D =
        K * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000 := rfl
    have hmH : (K + 1) * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) =
        K * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) +
          (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) := Nat.succ_mul _ _
    have eS : r15APCGSchedC n m (K + 1) D = (K + 1) * (r15APCGAllC n m D + 4000) + 2000 := rfl
    have eS' : r15APCGSchedC n m K D = K * (r15APCGAllC n m D + 4000) + 2000 := rfl
    have hmS : (K + 1) * (r15APCGAllC n m D + 4000) =
        K * (r15APCGAllC n m D + 4000) + (r15APCGAllC n m D + 4000) := Nat.succ_mul _ _
    have eA : r15APCGAllC n m D = n * (r15APCGRoundC n m D + 4000) + 1000 := rfl
    exact ⟨L'', _, k, N, h, hL'', by omega, by omega⟩

/-! ## The pipeline F26 on every well-formed raw input, bounded -/

theorem r15APCG_stateSize {n m : Nat} (L : Nat → List r15APRRec)
    (hL : ∀ w, w < n → r15APCGOk n m (L w)) :
    Tree.size (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) ≤
      n * (n + r15APCGH n m + 2) + 1 :=
  r15APPC_states (fun u => r15APRState u (L u)) (n + r15APCGH n m + 2) n
    (fun w hw => by
      have hs := r15APCG_okSize (hL w hw)
      have e : Tree.size (r15APRState w (L w)) =
          Tree.size (Tree.num w) + Tree.size (r15APRList (L w)) + 1 := rfl
      have hn := r15APRSize_num w
      omega) n 0 (by omega)

/-- **Every well-formed raw input**: an actual F26 run in the guard's program, of
weight `≤ r15APCGPipeC x.n x.m x.K D` (`D` any bound on the inbox row lengths),
classified as `leaf` or a cover-checked selection. -/
theorem r15APCGPipe (x : r15APIVRaw) (hx : x.WF) (D : Nat) (hD : ∀ row ∈ x.ins, row.length ≤ D) :
    ∃ (r : Tree) (k N : Nat), Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APRPipeF r k N ∧
      N ≤ r15APCGPipeC x.n x.m x.K D ∧
      (r = .leaf ∨ ∃ R, r = .stem (.fork (Tree.num x.n) (r15APRStripT R)) ∧
        r15APRCoverT (Tree.num x.n) .leaf (Tree.num x.m) R = true) := by
  obtain ⟨hv, hR, hI, hRs, hins⟩ := hx
  have V := r15APIVQ_hyp'.base
  have hL0 : ∀ w, w < x.n → r15APCGOk x.n x.m (x.Rs.getD w []) := by
    intro w _
    rcases r15APCG_getD_or x.Rs w [] with h | h
    · exact hRs _ h
    · rw [h]
      exact ⟨rfl, fun r hr => by simp at hr⟩
  have hD' : ∀ v, (x.ins.getD v []).length ≤ D := by
    intro v
    rcases r15APCG_getD_or x.ins v [] with h | h
    · exact hD _ h
    · rw [h]
      exact Nat.zero_le _
  have hins' : ∀ v, ∀ w ∈ x.ins.getD v [], w < x.n := fun v w hw =>
    let ⟨row, hr, hw'⟩ := r15APBR_getD_mem x.ins v w hw
    hins row hr w hw'
  have eS : r15APRTList (r15APIVStatesL 0 x.Rs) =
      r15APRTList (r15APRStates (fun u => r15APRState u (x.Rs.getD u [])) 0 x.n) := by
    have h0 := r15APBR_statesL x.Rs 0
    simp only [Nat.sub_zero] at h0
    rw [h0, hR]
  have eI : r15APIVInsTree x.ins =
      r15APRTList (r15APRStates (fun u => r15APRTList ((x.ins.getD u []).map Tree.num)) 0 x.n) := by
    have h0 := r15APBR_mapStates (fun row : List Nat => r15APRTList (row.map Tree.num)) [] x.ins 0
    simp only [Nat.sub_zero] at h0
    show r15APRTList (x.ins.map (fun row => r15APRTList (row.map Tree.num))) = _
    rw [h0, hI]
  obtain ⟨L', hist, k1, N1, h1, hL', hN1, hH⟩ := r15APCGSched r15APIVQ V.base x.n x.m D
    (fun v => x.ins.getD v []) hins' hD' x.K (fun u => x.Rs.getD u []) hL0
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRSelect_run r15APIVQ V x.n x.m x.v
    (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n) hist
  obtain ⟨k, N, h, hN⟩ := r15APRPipe_comp r15APIVQ V h1 h2
  have hst := r15APCG_stateSize L' hL'
  have eSel : r15APRSelB x.n x.m x.v (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n) hist =
      r15APRHistB (Tree.num x.n) hist + 5000 * (x.v + 1) +
        9000 * Tree.size (r15APRTList (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n)) +
        2000 * (x.m + 1) + 6000 := rfl
  have eP : r15APCGPipeC x.n x.m x.K D =
      r15APCGSchedC x.n x.m x.K D + r15APCGSelC x.n x.m x.K D + 1000 := rfl
  have eSC : r15APCGSelC x.n x.m x.K D = r15APCGHistC x.n x.K D + 5000 * x.n +
      9000 * (x.n * (x.n + r15APCGH x.n x.m + 2) + 1) + 2000 * (x.m + 1) + 6000 := rfl
  refine ⟨r15APRSelectSpec x.n x.m x.v (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n) hist,
    k, N, ?_, by omega, r15APBRSelectSpec_class x.n x.m x.v
      (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n) hist⟩
  show Tree.gcRunC (garProg ++ r15APIVQ)
    [.fork (.fork (Tree.num x.n) (.fork (Tree.num x.m) (Tree.num x.v)))
      (.fork (Tree.num x.K) (.fork (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins)))]
    r15APRPipeF _ k N
  rw [eS, eI]
  exact h

/-! ## Dimensions and row lengths below the input size -/

theorem r15APCG_tlist_lower : ∀ xs : List Tree, 2 * xs.length + 1 ≤ Tree.size (r15APRTList xs)
  | [] => by decide
  | t :: ts => by
    have ih := r15APCG_tlist_lower ts
    have ht := r15APRSize_pos t
    have e : Tree.size (r15APRTList (t :: ts)) = Tree.size t + Tree.size (r15APRTList ts) + 1 := rfl
    rw [e, List.length_cons]
    omega

theorem r15APCG_tlist_mem : ∀ (ts : List Tree) (t : Tree), t ∈ ts →
    Tree.size t ≤ Tree.size (r15APRTList ts)
  | [], _, h => by simp at h
  | u :: ts, t, h => by
    have e : Tree.size (r15APRTList (u :: ts)) = Tree.size u + Tree.size (r15APRTList ts) + 1 := rfl
    rcases List.mem_cons.1 h with e' | e'
    · subst e'
      rw [e]
      omega
    · have := r15APCG_tlist_mem ts t e'
      rw [e]
      omega

theorem r15APCG_encodeSize (x : r15APIVRaw) :
    Tree.size x.encode = (Tree.size (Tree.num x.n) +
        (Tree.size (Tree.num x.m) + Tree.size (Tree.num x.v) + 1) + 1) +
      (Tree.size (Tree.num x.K) + (Tree.size (r15APRTList (r15APIVStatesL 0 x.Rs)) +
        Tree.size (r15APIVInsTree x.ins) + 1) + 1) + 1 := rfl

/-- **The input's numerals are below its serialized size.** -/
theorem r15APCG_dims (x : r15APIVRaw) :
    x.n < Tree.size x.encode ∧ x.m < Tree.size x.encode ∧ x.K < Tree.size x.encode := by
  have e := r15APCG_encodeSize x
  have h1 := r15APRSize_num x.n
  have h2 := r15APRSize_num x.m
  have h3 := r15APRSize_num x.K
  refine ⟨by omega, by omega, by omega⟩

/-- **Every inbox row is shorter than the input.** -/
theorem r15APCG_rowLen (x : r15APIVRaw) : ∀ row ∈ x.ins, row.length ≤ Tree.size x.encode := by
  intro row hr
  have h1 := r15APCG_tlist_lower (row.map Tree.num)
  have h2 := r15APCG_tlist_mem (x.ins.map (fun row => r15APRTList (row.map Tree.num)))
    (r15APRTList (row.map Tree.num)) (List.mem_map_of_mem hr)
  have e := r15APCG_encodeSize x
  have e2 : Tree.size (r15APIVInsTree x.ins) =
      Tree.size (r15APRTList (x.ins.map (fun row => r15APRTList (row.map Tree.num)))) := rfl
  rw [List.length_map] at h1
  omega

/-! ## Monotonicity of the closed F26 bound -/

theorem r15APCG_pipeC_mono {n m K D n' m' K' D' : Nat} (hn : n ≤ n') (hm : m ≤ m')
    (hK : K ≤ K') (hD : D ≤ D') : r15APCGPipeC n m K D ≤ r15APCGPipeC n' m' K' D' := by
  have eW : r15APCGW n m = m + 2 * n + 8 := rfl
  have eW' : r15APCGW n' m' = m' + 2 * n' + 8 := rfl
  have hW : r15APCGW n m ≤ r15APCGW n' m' := by omega
  have h1 : m * r15APCGW n m ≤ m' * r15APCGW n' m' := Nat.mul_le_mul hm hW
  have eH : r15APCGH n m = 1 + m * r15APCGW n m := rfl
  have eH' : r15APCGH n' m' = 1 + m' * r15APCGW n' m' := rfl
  have hH : r15APCGH n m ≤ r15APCGH n' m' := by omega
  have eX : r15APCGRecvX n m = 3000 * n + 27000 * r15APCGH n m + 9000 := rfl
  have eX' : r15APCGRecvX n' m' = 3000 * n' + 27000 * r15APCGH n' m' + 9000 := rfl
  have hX : r15APCGRecvX n m ≤ r15APCGRecvX n' m' := by omega
  have h2 : D * (2000 * n + 8000) ≤ D' * (2000 * n' + 8000) := Nat.mul_le_mul hD (by omega)
  have h3 : D * r15APCGRecvX n m ≤ D' * r15APCGRecvX n' m' := Nat.mul_le_mul hD hX
  have eR : r15APCGRoundC n m D =
      2000 * n + D * (2000 * n + 8000) + D * r15APCGRecvX n m + 4000 := rfl
  have eR' : r15APCGRoundC n' m' D' =
      2000 * n' + D' * (2000 * n' + 8000) + D' * r15APCGRecvX n' m' + 4000 := rfl
  have hR : r15APCGRoundC n m D ≤ r15APCGRoundC n' m' D' := by omega
  have h4 : n * (r15APCGRoundC n m D + 4000) ≤ n' * (r15APCGRoundC n' m' D' + 4000) :=
    Nat.mul_le_mul hn (by omega)
  have eA : r15APCGAllC n m D = n * (r15APCGRoundC n m D + 4000) + 1000 := rfl
  have eA' : r15APCGAllC n' m' D' = n' * (r15APCGRoundC n' m' D' + 4000) + 1000 := rfl
  have hA : r15APCGAllC n m D ≤ r15APCGAllC n' m' D' := by omega
  have h5 : K * (r15APCGAllC n m D + 4000) ≤ K' * (r15APCGAllC n' m' D' + 4000) :=
    Nat.mul_le_mul hK (by omega)
  have eS : r15APCGSchedC n m K D = K * (r15APCGAllC n m D + 4000) + 2000 := rfl
  have eS' : r15APCGSchedC n' m' K' D' = K' * (r15APCGAllC n' m' D' + 4000) + 2000 := rfl
  have h6 : n * (5 * D + 2) ≤ n' * (5 * D' + 2) := Nat.mul_le_mul hn (by omega)
  have eL : r15APCGLogC n D = n * (5 * D + 2) + 1 := rfl
  have eL' : r15APCGLogC n' D' = n' * (5 * D' + 2) + 1 := rfl
  have hL : r15APCGLogC n D ≤ r15APCGLogC n' D' := by omega
  have h7 : K * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) ≤
      K' * (3000 * (n' + 1) + 3000 * r15APCGLogC n' D' + 2000) := Nat.mul_le_mul hK (by omega)
  have eHC : r15APCGHistC n K D =
      K * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000 := rfl
  have eHC' : r15APCGHistC n' K' D' =
      K' * (3000 * (n' + 1) + 3000 * r15APCGLogC n' D' + 2000) + 2000 := rfl
  have h8 : n * (n + r15APCGH n m + 2) ≤ n' * (n' + r15APCGH n' m' + 2) :=
    Nat.mul_le_mul hn (by omega)
  have eSel : r15APCGSelC n m K D = r15APCGHistC n K D + 5000 * n +
      9000 * (n * (n + r15APCGH n m + 2) + 1) + 2000 * (m + 1) + 6000 := rfl
  have eSel' : r15APCGSelC n' m' K' D' = r15APCGHistC n' K' D' + 5000 * n' +
      9000 * (n' * (n' + r15APCGH n' m' + 2) + 1) + 2000 * (m' + 1) + 6000 := rfl
  have eP : r15APCGPipeC n m K D = r15APCGSchedC n m K D + r15APCGSelC n m K D + 1000 := rfl
  have eP' : r15APCGPipeC n' m' K' D' =
      r15APCGSchedC n' m' K' D' + r15APCGSelC n' m' K' D' + 1000 := rfl
  omega

/-! ## The guard and the guarded wrapper on every tree -/

/-- The closed part of the guard's count on accepted input of size `s`. -/
def r15APCGGuardC (s : Nat) : Nat := r15APCGPipeC s s s s + 1000

/-- The closed part of the wrapper's count on accepted input of size `s`
(guard + original solver + original verifier + composition overheads). -/
def r15APCGWrapC (s : Nat) : Nat :=
  r15APCGGuardC s + r15APSTSolveB s s + r15APPCVerC s s + 2000

/-- **The guard on every accepted tree**: decoded input `x` (dimensions `x.n`,
`x.m`), the actual recognizer run (weight `N32`), and the unique guard count
`M + 18` with `M ≤ N32 + r15APCGPipeC x.n x.m x.K (size I) + 1000 ≤ N32 +
r15APCGGuardC (size I)`; the result is `leaf` or `stem (r15APInstance G b)` with
`G : r15AffineGraph x.n x.m`. -/
theorem r15APCGGuard_accepted (I : Tree) (h : r15APIVInputT I = true) :
    ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧
      ∃ (r : Tree) (N32 M : Nat),
        (∃ k, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVInputF (gtBool true) k N32) ∧
        M ≤ N32 + r15APCGPipeC x.n x.m x.K (Tree.size I) + 1000 ∧
        M ≤ N32 + r15APCGGuardC (Tree.size I) ∧
        Tree.EvalC r15APIVGuardPipe I r (M + 18) ∧
        (∀ {r' : Tree} {c : Nat}, Tree.EvalC r15APIVGuardPipe I r' c → r' = r ∧ c = M + 18) ∧
        (r = .leaf ∨ ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
          r = .stem (r15APInstance G b)) := by
  obtain ⟨x, hx, rfl⟩ := r15APIVInputT_sound I h
  have V := r15APIVQ_hyp'
  obtain ⟨r, kp, N26, hp, hN26, hcls⟩ :=
    r15APCGPipe x hx (Tree.size x.encode) (r15APCG_rowLen x)
  obtain ⟨k1, N32, h1⟩ := r15APIVInput_run r15APIVQ V x.encode
  rw [h] at h1
  obtain ⟨k2, M, hg, hM⟩ : ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APIVGuardF r k N ∧
      N ≤ N32 + N26 + 1000 :=
    r15APRLe (garCCS h1 V.input (.var rfl) (.call (.var rfl) V.base.pipe hp)) (by omega)
  have hG : Tree.EvalC r15APIVGuardPipe x.encode r (M + 18) := gcEntry_sim V.guard hg
  obtain ⟨hn, hm, hK⟩ := r15APCG_dims x
  have hmono := r15APCG_pipeC_mono (n := x.n) (m := x.m) (K := x.K) (D := Tree.size x.encode)
    (n' := Tree.size x.encode) (m' := Tree.size x.encode) (K' := Tree.size x.encode)
    (D' := Tree.size x.encode) (by omega) (by omega) (by omega) (Nat.le_refl _)
  have eG : r15APCGGuardC (Tree.size x.encode) =
      r15APCGPipeC (Tree.size x.encode) (Tree.size x.encode) (Tree.size x.encode)
        (Tree.size x.encode) + 1000 := rfl
  refine ⟨x, hx, rfl, r, N32, M, ⟨k1, h1⟩, by omega, by omega, hG, fun h' => h'.det hG, ?_⟩
  rcases hcls with hl | ⟨R, hr, hc⟩
  · exact Or.inl hl
  · obtain ⟨G, b, e⟩ := r15APBR_cover_instance x.n x.m R hc
    exact Or.inr ⟨G, b, by rw [hr, e]⟩

/-- **The guard on every rejected tree**: unique count `M + 18`, `M ≤ N32 + 1000`. -/
theorem r15APCGGuard_rejected (I : Tree) (h : r15APIVInputT I = false) :
    ∃ (N32 M : Nat),
      (∃ k, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVInputF (gtBool false) k N32) ∧
      M ≤ N32 + 1000 ∧ Tree.EvalC r15APIVGuardPipe I .leaf (M + 18) ∧
      (∀ {r' : Tree} {c : Nat}, Tree.EvalC r15APIVGuardPipe I r' c → r' = .leaf ∧ c = M + 18) := by
  have V := r15APIVQ_hyp'
  obtain ⟨k1, N32, h1⟩ := r15APIVInput_run r15APIVQ V I
  rw [h] at h1
  obtain ⟨k2, M, hg, hM⟩ : ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVGuardF .leaf k N ∧
      N ≤ N32 + 1000 :=
    r15APRLe (garCCL h1 V.input (.var rfl) .leaf) (by omega)
  have hG : Tree.EvalC r15APIVGuardPipe I .leaf (M + 18) := gcEntry_sim V.guard hg
  exact ⟨N32, M, ⟨k1, h1⟩, hM, hG, fun h' => h'.det hG⟩

/-- **The guarded wrapper on every rejected tree**: `leaf` at the unique count
`(M + 18) + 1 + 2` with `M ≤ N32 + 1000`. -/
theorem r15APCGGuardSolveCheck_rejected (I : Tree) (h : r15APIVInputT I = false) :
    ∃ (N32 c : Nat),
      (∃ k, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVInputF (gtBool false) k N32) ∧
      c ≤ N32 + 1021 ∧ Tree.EvalC r15APIVGuardSolveCheck I .leaf c ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' → r' = .leaf ∧ c' = c) := by
  obtain ⟨N32, M, h1, hM, hG, _⟩ := r15APCGGuard_rejected I h
  have hT : Tree.EvalC r15APIVGuardSolveCheck I .leaf ((M + 18) + 1 + 2) :=
    r15NetCompose_cost (u := M + 18) (v := 1) hG r15APRWc_leaf
  exact ⟨N32, _, h1, by omega, hT, fun h' => h'.det hT⟩

/-- **The guarded wrapper on every accepted tree**: the decoded input `x`, the
actual recognizer run (weight `N32`), and either `leaf` or the original solver's
witness and the original verifier's acceptance on the decoded instance
`G : r15AffineGraph x.n x.m`, at the unique count `c` with
`c ≤ N32 + r15APCGPipeC x.n x.m x.K (size I) + r15APSTSolveB x.n x.m +
r15APPCVerC x.n x.m + 2000 ≤ N32 + r15APCGWrapC (size I)`. -/
theorem r15APCGGuardSolveCheck_accepted (I : Tree) (h : r15APIVInputT I = true) :
    ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧ ∃ N32 : Nat,
      (∃ k, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVInputF (gtBool true) k N32) ∧
      ((∃ c, Tree.EvalC r15APIVGuardSolveCheck I .leaf c ∧
          c ≤ N32 + r15APCGPipeC x.n x.m x.K (Tree.size I) + 1021 ∧
          c ≤ N32 + r15APCGWrapC (Tree.size I) ∧
          ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' →
            r' = .leaf ∧ c' = c) ∨
        (∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m) (c : Nat),
          Tree.EvalC r15APIVGuardSolveCheck I
            (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt) c ∧
          c ≤ N32 + r15APCGPipeC x.n x.m x.K (Tree.size I) + r15APSTSolveB x.n x.m +
            r15APPCVerC x.n x.m + 2000 ∧
          c ≤ N32 + r15APCGWrapC (Tree.size I) ∧
          ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' →
            r' = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)))
              Tree.tt ∧ c' = c)) := by
  obtain ⟨x, hx, hI, r, N32, M, h1, hM, hM', hG, _, hcls⟩ := r15APCGGuard_accepted I h
  subst hI
  obtain ⟨hn, hm, hK⟩ := r15APCG_dims x
  have hmonoP := r15APCG_pipeC_mono (n := x.n) (m := x.m) (K := x.K) (D := Tree.size x.encode)
    (n' := Tree.size x.encode) (m' := Tree.size x.encode) (K' := Tree.size x.encode)
    (D' := Tree.size x.encode) (by omega) (by omega) (by omega) (Nat.le_refl _)
  have hmonoS := r15APSZ_solveB_mono (n := x.n) (m := x.m) (n' := Tree.size x.encode)
    (m' := Tree.size x.encode) (by omega) (by omega)
  have hmonoV := r15APPC_verC_mono (n := x.n) (m := x.m) (n' := Tree.size x.encode)
    (m' := Tree.size x.encode) (by omega) (by omega)
  have eG : r15APCGGuardC (Tree.size x.encode) =
      r15APCGPipeC (Tree.size x.encode) (Tree.size x.encode) (Tree.size x.encode)
        (Tree.size x.encode) + 1000 := rfl
  have eW : r15APCGWrapC (Tree.size x.encode) = r15APCGGuardC (Tree.size x.encode) +
      r15APSTSolveB (Tree.size x.encode) (Tree.size x.encode) +
      r15APPCVerC (Tree.size x.encode) (Tree.size x.encode) + 2000 := rfl
  refine ⟨x, hx, rfl, N32, h1, ?_⟩
  rcases hcls with hl | ⟨G, b, hr⟩
  · subst hl
    have hT : Tree.EvalC r15APIVGuardSolveCheck x.encode .leaf ((M + 18) + 1 + 2) :=
      r15NetCompose_cost (u := M + 18) (v := 1) hG r15APRWc_leaf
    exact Or.inl ⟨_, hT, by omega, by omega, fun h' => h'.det hT⟩
  · subst hr
    obtain ⟨Ns, hs⟩ := r15APSolver_code G b
    obtain ⟨Nv, hv, hNv⟩ := r15APVerifier_solver G b
    have hNs := (r15APSTSolver_unique G b hs).2
    have hV := r15APPC_verC G b
    have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
    have hW := r15APRWc_stem hsc
    have hT : Tree.EvalC r15APIVGuardSolveCheck x.encode
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        ((M + 18) + (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) + 2) :=
      r15NetCompose_cost (u := M + 18) (v := ((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) hG hW
    exact Or.inr ⟨G, b, _, hT, by omega, by omega, fun h' => h'.det hT⟩

/-! ## Closed-arithmetic controls (kernel `rfl`) -/

theorem r15APCG_control_values :
    r15APCGH 2 1 = 14 ∧ r15APCGRecvX 2 1 = 393000 ∧ r15APCGLogC 2 1 = 15 := ⟨rfl, rfl, rfl⟩

end Gat
end TreeCalculus

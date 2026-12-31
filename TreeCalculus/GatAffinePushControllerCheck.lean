/-
# Total cost and exact results of selection, update and fresh verification

The old certificate is never reused on the changed instance. A successful
outer result includes the new instance, its newly computed raw witness, the
verifier flag, and the separate outcome of testing the supplied table.
-/
import TreeCalculus.GatAffinePushController

namespace TreeCalculus
namespace Gat

/-- A malformed table refuses. A canonical one faces the changed edge tests. -/
def r15APCTTests {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (F : Nat) (t ans : Tree) : Prop :=
  (r15APLenOkT t (Tree.num n) = false ∧ ans = .leaf) ∨
  ∃ a : r15AffineAssignment n, t = r15APTableCode (Array.ofFn a) ∧
    ans = r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome a)) F)

theorem r15APCT_table {n : Nat} (t : Tree) (h : r15APLenOkT t (Tree.num n) = true) :
    ∃ a : r15AffineAssignment n, t = r15APTableCode (Array.ofFn a) := by
  obtain ⟨l, hl, he⟩ := r15APDec_len t n h
  subst n
  refine ⟨fun i => l[i.val], ?_⟩
  simpa only [r15APTableCode, Array.toList_ofFn, List.ofFn_getElem] using he

theorem r15APCT_tests_run {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (F : Nat) (t : Tree) :
    ∃ ans d, Tree.EvalC r15APRealizer (.fork (Tree.num F) (.fork (r15APInstance G b) t)) ans d ∧
      r15APCTTests G b F t ans ∧
      d ≤ (m + 1) * r15APTestStep n + 3000 * r15APSize t + 3018 := by
  cases ht : r15APLenOkT t (Tree.num n) with
  | false =>
    obtain ⟨_, h, hb⟩ := r15APRealize_malformed G b t F ht
    exact ⟨_, _, h, Or.inl ⟨ht, rfl⟩, by omega⟩
  | true =>
    obtain ⟨a, rfl⟩ := r15APCT_table t ht
    obtain ⟨_, h, hb⟩ := r15APRealize_run G b a F
    exact ⟨_, _, h, Or.inr ⟨a, rfl, rfl⟩, by omega⟩

def r15APCTAnswer {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (ans : Tree) : Tree :=
  .fork (r15APCTChecked (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) ans

def r15APCTWork (n m : Nat) (t : Tree) : Nat :=
  r15APCSolveB n m + r15APPCVerC n m + (m + 1) * r15APTestStep n + 3000 * r15APSize t + 3200

/-- The second verification is executed even if the supplied table fails.
The two branches of Zip both see the result of the same update. -/
theorem r15APCT_back {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (F : Nat) (t : Tree) :
    ∃ ans d, Tree.EvalC r15APCTBack (r15APCTReady (r15APInstance G b) F t)
        (r15APCTAnswer G b ans) d ∧
      r15APCTTests G b F t ans ∧ d ≤ r15APCTWork n m t := by
  obtain ⟨Ns, hs, hNs⟩ := r15APCSolver_bound G b
  obtain ⟨Nv, hv, hNv⟩ := r15APVerifier_solver G b
  have hvb := r15APPC_verC G b
  obtain ⟨ans, d, ht, ha, hd⟩ := r15APCT_tests_run G b F t
  have hc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
  have hz := r15APCTZip_run
    (r15NetCompose_cost (r15APCTLeft_run _ (.fork (Tree.num F) (.fork (r15APInstance G b) t))) hc)
    (r15NetCompose_cost (r15APCTRight_run (r15APInstance G b) _) ht)
  exact ⟨ans, _, Tree.EvalC.tstem hz, ha, by unfold r15APCTWork; omega⟩

theorem r15APCT_run {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    {I raw : Tree} {c : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck I (r15APCTChecked (r15APInstance G b) raw) c)
    (F : Nat) (e : Fin m) (t : Tree) (hf : r15APPolicy ≤ F) :
    ∃ ans j, Tree.EvalC r15APController (.fork (r15APCTCmd F e.val t) I)
        (r15APCTAnswer G (r15AffineToggleEdge b e) ans) j ∧
      r15APCTTests G (r15AffineToggleEdge b e) (F - r15APPolicy) t ans ∧
      j ≤ c + r15APUpdateB e.val + r15APCTWork n m t + 5020 := by
  obtain ⟨d, hu, hd⟩ := r15APCT_admit G b raw F e t hf
  obtain ⟨ans, f, hv, ha, hb⟩ := r15APCT_back G (r15AffineToggleEdge b e) (F - r15APPolicy) t
  exact ⟨ans, _, r15APCT_join h hu hv, ha, by omega⟩

/-- The policy debit and test debit are distinct from the EvalC bound. -/
def r15APCTBound (s k : Nat) (t : Tree) : Nat :=
  r15APQCRecB s + r15APCGWrapC s + r15APUpdateB k + r15APCTWork s s t + 5020

theorem r15APCTWork_le {n m s : Nat} (hn : n ≤ s) (hm : m ≤ s) (t : Tree) :
    r15APCTWork n m t ≤ r15APCTWork s s t := by
  have h1 := r15APCSolveB_mono hn hm
  have h2 := r15APPC_verC_mono hn hm
  have h3 := r15APCTestWork_mono hn hm
  unfold r15APCTWork
  omega

/-- Explain the entire return, including the provenance of the pre-update
edges. Successful verification refers to the new offset, not the old one. -/
def r15APCTTrace (I : Tree) (F k : Nat) (t old z : Tree) : Prop :=
  (old = .leaf ∧ z = .leaf) ∨
  ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧ r15APHSNoConflict x ∧ r15APHSMergeExact x ∧
    ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
      r15APPVEdgesFrom x G b ∧
      old = r15APCTChecked (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) ∧
      (((x.m ≤ k ∨ F < r15APPolicy) ∧ z = .leaf) ∨
        ∃ (e : Fin x.m) (ans : Tree), k = e.val ∧ r15APPolicy ≤ F ∧
          z = r15APCTAnswer G (r15AffineToggleEdge b e) ans ∧
          r15AffinePushRawSound G (r15AffineToggleEdge b e)
            (r15AffinePushSolveRaw G (r15AffineToggleEdge b e)) ∧
          r15APCTTests G (r15AffineToggleEdge b e) (F - r15APPolicy) t ans)

/-- Total on arbitrary raw network and table trees, with numeric command
fields. The quantified prefix is a subrun in the construction of the whole
execution. Its cost is already included in the bound. -/
theorem r15APCT_every (I : Tree) (F k : Nat) (t : Tree) :
    ∃ z j, Tree.EvalC r15APController (.fork (r15APCTCmd F k t) I) z j ∧
      j ≤ r15APCTBound (Tree.size I) k t ∧
      (∀ {z' j'}, Tree.EvalC r15APController (.fork (r15APCTCmd F k t) I) z' j' →
        z' = z ∧ j' = j) ∧
      ∃ old c, Tree.EvalC r15APIVGuardSolveCheck I old c ∧ r15APCTTrace I F k t old z := by
  obtain ⟨old, c, h, hc, _, hf, ht⟩ := r15APWDWrap_every I
  unfold r15APCTBound
  by_cases hl : old = .leaf
  · subst old
    obtain ⟨_, hrun, hj⟩ := r15APCT_initial_refusal (r15APCTCmd F k t) h
    exact ⟨_, _, hrun, by omega, fun h' => h'.det hrun, _, c, h, Or.inl ⟨rfl, rfl⟩⟩
  have hi : r15APIVInputT I = true := by
    cases he : r15APIVInputT I with
    | false => exact (hl (hf he).1).elim
    | true => rfl
  obtain ⟨x, hx, he, hcls, _⟩ := ht hi
  rcases hcls with ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨_, _, hn, hm, G, b, ho, hp⟩
  · exact (hl ho).elim
  · exact (hl ho).elim
  subst old
  by_cases hd : x.m ≤ k ∨ F < r15APPolicy
  · obtain ⟨_, hrun, hj⟩ := r15APCT_refused G b h F k t hd
    exact ⟨_, _, hrun, by omega, fun h' => h'.det hrun, _, c, h,
      Or.inr ⟨x, hx, he, hn, hm, G, b, hp, rfl, Or.inl ⟨hd, rfl⟩⟩⟩
  let e : Fin x.m := ⟨k, by omega⟩
  have hfuel : r15APPolicy ≤ F := by omega
  obtain ⟨ans, j, hrun, ha, hj⟩ := r15APCT_run G b h F e t hfuel
  obtain ⟨hn', hm', _⟩ := r15APCG_dims x
  have hw := r15APCTWork_le (Nat.le_of_lt hn') (Nat.le_of_lt hm') t
  rw [← he] at hw
  have hs := r15AffinePushCheckRaw_sound G (r15AffineToggleEdge b e) _
    (r15AffinePushSolveRaw_checked G (r15AffineToggleEdge b e))
  have hk : e.val = k := rfl
  rw [hk] at hj
  exact ⟨_, _, hrun, by omega, fun h' => h'.det hrun, _, c, h,
    Or.inr ⟨x, hx, he, hn, hm, G, b, hp, rfl, Or.inr ⟨e, ans, rfl, hfuel, rfl, hs, ha⟩⟩⟩

/-- Nonvacuity. After learning the second record, either edge can be
changed. The fresh certificate is returned even for a bad supplied table. -/
theorem r15APCT_learning (F : Nat) (hf : r15APPolicy ≤ F) (e : Fin 2) (t : Tree) :
    ∃ (G : r15AffineGraph 2 2) (b : r15AffineOffset 2) (ans : Tree) (j : Nat),
      r15APPVEdgesFrom r15APWHLearnRaw G b ∧
      Tree.EvalC r15APController (.fork (r15APCTCmd F e.val t) r15APWHLearnRaw.encode)
        (r15APCTAnswer G (r15AffineToggleEdge b e) ans) j ∧
      r15APCTTests G (r15AffineToggleEdge b e) (F - r15APPolicy) t ans ∧
      j ≤ r15APWDWrapB r15APWHLearnRaw 1 + r15APUpdateB e.val + r15APCTWork 2 2 t + 5020 := by
  obtain ⟨inst, raw, c, h, _, _, G, b, hi, _, hp, _⟩ := r15APWDNext_learning
  subst inst
  obtain ⟨hD, _⟩ := r15APWD_ctl_learning
  have hc := (r15APWDWrap_run _ r15APWH_learnWF 1 hD h).1
  obtain ⟨ans, j, hrun, ha, hj⟩ := r15APCT_run G b h F e t hf
  exact ⟨G, b, ans, j, hp, hrun, ha,
    Nat.le_trans hj (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hc _) _) _)⟩

end Gat
end TreeCalculus

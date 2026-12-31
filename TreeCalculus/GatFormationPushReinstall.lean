/-
# Reinstall the last operation of a returned record

The head owns the only live balance. The stack holds old zero-balance
records. Reinstallation passes the recovered base and a checked message
to the original current-certificate installer, then discards the message.
-/
import TreeCalculus.GatFormationPushRetain

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp6State (k : Nat) (e : gfpsData) (H : Tree) := Tree.fork (gfpiCode k e) H
def gfp6Save (e : gfpsData) (H : Tree) := gfp6State 0 e H
def gfp6Next (e : gfpsData) (b : Bool) := gfpsOf (gfp6Base e) b

theorem gfp6_next_ok {e : gfpsData} (h : gfpsInvariant e) (b : Bool) :
    gfpsInvariant (gfp6Next e b) := gfps_of_invariant _ (gfp6_base_valid h) b

def gfp6Guard := gfbComp gfpiAdmit gfp6Head
def gfp6Funded := gfbComp gfpkPos (gfbComp gfp6Tok gfp6Head)
def gfp6Pack := gnpPairPrograms (gnpPairPrograms (gfbComp gfp6Recover gfp6Head) Tree.sndT)
  (gnpPairPrograms (gfbComp gfp6Freeze gfp6Head) gfp6Body)
def gfp6Unpack := gnpPairPrograms gfp6Head Tree.sndT
def gfp6Change := gfpcIf gfp6Guard (gfpcIf (gfbComp gfpxAdmit Tree.sndT)
  (gfpcIf gfp6Funded (gfbComp gfp6Unpack (gfbComp gfpiInstall gfp6Pack))))

theorem gfp6_first (D H M : Tree) :
    Tree.EvalC gfp6Head (.fork (.fork D H) M) D 8 :=
  r15NetCompose_cost (Tree.gcFst (.fork D H) M) (Tree.gcFst D H)

theorem gfp6_tail (D H M : Tree) :
    Tree.EvalC gfp6Body (.fork (.fork D H) M) H 11 :=
  r15NetCompose_cost (Tree.gcFst (.fork D H) M) (Tree.gcSnd D H)

theorem gfp6_pack (k : Nat) (e : gfpsData) (H M : Tree) :
    Tree.EvalC gfp6Pack (.fork (gfp6State k e H) M)
      (.fork (.fork (gfpxCode k (gfp6Base e)) M) (gfp6Save e H)) (gfp6TableCost e + 200) := by
  have h := gfp6_first (gfpiCode k e) H M
  exact (gnpPairPrograms_exec (gnpPairPrograms_exec (r15NetCompose_cost h (gfp6_recover k e))
    (Tree.gcSnd (gfp6State k e H) M)) (gnpPairPrograms_exec (r15NetCompose_cost h (gfp6_freeze k e))
      (gfp6_tail (gfpiCode k e) H M))).cast (by omega)

/-- No token from the message is used or transferred. -/
theorem gfp6_change (k t : Nat) (e : gfpsData) (m : gfpxData) (he : gfpsInvariant e)
    (hm : gfpxInvariant m) (H : Tree) :
    let M := gfpxCode t m
    let D := gfpiCode (k+1) e
    let A := gfpxCode (k+1) (gfp6Base e)
    let N := gfpiCode k (gfp6Next e m.bit)
    let S := gfp6Save e H
    ∃ a b i, Tree.EvalC gfpiAdmit D Tree.tt a ∧ Tree.EvalC gfpxAdmit M Tree.tt b ∧
      Tree.EvalC gfpiInstall (.fork (.fork A M) S) (.fork (.fork N M) S) i ∧
      Tree.EvalC gfp6Change (.fork (.fork D H) M) (.fork N S) (a + b + i + gfp6TableCost e + 298) := by
  intro M D A N S
  obtain ⟨_, ha⟩ := gfpi_admit_ok (k+1) e he
  obtain ⟨_, hb⟩ := gfpx_admit_ok t m hm
  obtain ⟨_, hi⟩ := gfpi_install_served k t (gfp6Base e) m (gfp6_base_valid he) hm
    (gfp5_current _ m hm) S
  have head := gfp6_first D H M
  have pos := r15NetCompose_cost (r15NetCompose_cost head (gfp6_tok (k+1) e)) (gfpk_pos_succ k)
  have unpack := gnpPairPrograms_exec (gfp6_first N M S) (Tree.gcSnd (.fork N M) S)
  have body := r15NetCompose_cost (r15NetCompose_cost (gfp6_pack (k+1) e H M) hi) unpack
  refine ⟨_, _, _, ha, hb, hi, ?_⟩
  exact (gfpc_if_pass (r15NetCompose_cost head ha)
    (gfpc_if_pass (r15NetCompose_cost (Tree.gcSnd (.fork D H) M) hb)
      (gfpc_if_pass pos body))).cast (by omega)

theorem gfp6_push (k : Nat) (e : gfpsData) (he : gfpsInvariant e) (H : Tree) (b : Bool) :
    ∃ n, Tree.EvalC gfp6Change (.fork (gfp6State (k+1) e H) (gfp5Wire b))
      (gfp6State k (gfp6Next e b) (gfp6Save e H)) n := by
  obtain ⟨_, _, _, _, _, _, h⟩ := gfp6_change k 0 e (gfp5Packet b) he (gfp5_packet_ok b) H
  exact ⟨_, h⟩

/-- Every paired raw input either passes all three gates or is returned
verbatim under a stem. The existing stack is opaque during a change. -/
theorem gfp6_change_total (D H M : Tree) :
    let I := Tree.fork (.fork D H) M
    ∃ O n, Tree.EvalC gfp6Change I O n ∧
      (∀ Y j, Tree.EvalC gfp6Change I Y j → Y = O ∧ j = n) ∧
      ((∃ k t e m, D = gfpiCode (k+1) e ∧ gfpsInvariant e ∧ M = gfpxCode t m ∧
        gfpxInvariant m ∧ O = gfp6State k (gfp6Next e m.bit) (gfp6Save e H)) ∨
       (O = .stem I ∧ (¬ gfpiAdmitted D ∨ ¬ gfpxAdmitted M ∨
         ∃ e, D = gfpiCode 0 e ∧ gfpsInvariant e))) := by
  intro I
  obtain ⟨v, _, ha, ia⟩ := gfpi_admit_iff D
  have ga := r15NetCompose_cost (gfp6_first D H M) ha
  cases v with
  | false =>
    refine ⟨_, _, gfpc_if_refuse ga, fun _ _ h => h.det (gfpc_if_refuse ga), ?_⟩
    exact .inr ⟨rfl, .inl (fun h => absurd (ia.mpr h) (by decide))⟩
  | true =>
    obtain ⟨k, e, rfl, he⟩ := ia.mp rfl
    obtain ⟨w, _, hb, ib⟩ := gfpx_admit_iff M
    have gb := r15NetCompose_cost (Tree.gcSnd (gfp6State k e H) M) hb
    cases w with
    | false =>
      have h : Tree.EvalC gfp6Change _ _ _ := gfpc_if_pass ga (gfpc_if_refuse gb)
      exact ⟨_, _, h, fun _ _ h' => h'.det h, .inr ⟨rfl,
        .inr (.inl (fun m => absurd (ib.mpr m) (by decide)))⟩⟩
    | true =>
      obtain ⟨t, m, rfl, hm⟩ := ib.mp rfl
      cases k with
      | zero =>
        have hz := r15NetCompose_cost (r15NetCompose_cost (gfp6_first (gfpiCode 0 e) H
          (gfpxCode t m)) (gfp6_tok 0 e)) gfpk_pos_zero
        have h : Tree.EvalC gfp6Change _ _ _ := gfpc_if_pass ga (gfpc_if_pass gb (gfpc_if_refuse hz))
        exact ⟨_, _, h, fun _ _ h' => h'.det h, .inr ⟨rfl, .inr (.inr ⟨e, rfl, he⟩)⟩⟩
      | succ k =>
        obtain ⟨_, _, _, _, _, _, h⟩ := gfp6_change k t e m he hm H
        exact ⟨_, _, h, fun _ _ h' => h'.det h, .inl ⟨k, t, e, m, rfl, he, rfl, hm, rfl⟩⟩

end TreeCalculus.Gat

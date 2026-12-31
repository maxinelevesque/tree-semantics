/-
# Run an old receipt while charging the live head

Depth zero selects the current version. Each successor follows one
saved link. Traversal is guarded, and the selected record must pass
admission before its checker runs. The debit always projects from the
current record, including when an older version supplies the answer.
-/
import TreeCalculus.GatFormationPushReinstall

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfp6Pick : Nat → Tree
  | 0 => gfprIfFork Tree.fstT
  | j+1 => gfprIfFork (gfbComp (gfp6Pick j) Tree.sndT)

def gfp6At : Nat → Tree → Tree
  | 0, .fork D _ => D
  | j+1, .fork _ H => gfp6At j H
  | _, _ => .leaf

theorem gfp6_pick (j : Nat) (T : Tree) :
    ∃ c, Tree.EvalC (gfp6Pick j) T (gfp6At j T) c ∧ c ≤ 16*j + 11 := by
  induction j generalizing T with
  | zero =>
    cases T with
    | leaf => exact ⟨_, gfpr_if_leaf _, by decide⟩
    | stem u => exact ⟨_, gfpr_if_stem _ u, by decide⟩
    | fork d h => exact ⟨_, gfpr_if_fork (Tree.gcFst d h), by decide⟩
  | succ j ih =>
    cases T with
    | leaf => exact ⟨_, gfpr_if_leaf _, by omega⟩
    | stem u => exact ⟨_, gfpr_if_stem _ u, by omega⟩
    | fork d h =>
      obtain ⟨_, hp, hc⟩ := ih h
      exact ⟨_, gfpr_if_fork (r15NetCompose_cost (Tree.gcSnd d h) hp), by omega⟩

def gfp6Selected (j : Nat) := gfbComp (gfp6Pick j) Tree.fstT
def gfp6Serve (j : Nat) :=
  gnpPairPrograms (gfbComp gfpiAnswer (gnpPairPrograms (gfp6Selected j) Tree.sndT))
    (gnpPairPrograms (gfbComp gfpiDebit Tree.fstT) gfp6Body)
def gfp6Use (j : Nat) :=
  gfpcIf gfp6Guard (gfpcIf gfp6Funded
    (gfpcIf (gfbComp gfpiAdmit (gfp6Selected j)) (gfp6Serve j)))

def gfp6Test (e : gfpsData) (J : Judgement) (d : Deriv) :=
  check (gfpsExt2 e.choice e.fresh e.fresh2) J d

/-- The projected checker runs on the caller's query. The returned state
retains the same saved versions, never the selected version's counter. -/
theorem gfp6_use_cost {j k t p : Nat} {e old : gfpsData} {H : Tree}
    (he : gfpsInvariant e) (ho : gfpsInvariant old)
    (hp : Tree.EvalC (gfp6Pick j) (gfp6State (k+1) e H) (gfpiCode t old) p)
    (J : Judgement) (d : Deriv) :
    let D := gfpiCode (k+1) e
    let V := gfpiCode t old
    let Q := r15NetProofPair J d
    let y := gtBool (gfp6Test old J d)
    ∃ a b c u, Tree.EvalC gfpiAdmit D Tree.tt a ∧ Tree.EvalC gfpiAdmit V Tree.tt b ∧
      Tree.EvalC gfpiDebit (.fork D H) (gfpiCode k e) c ∧
      Tree.EvalC gfpiAnswer (.fork V Q) y u ∧
      Tree.EvalC (gfp6Use j) (.fork (.fork D H) Q) (.fork y (gfp6State k e H))
        (a + b + c + u + 2*p + 118) := by
  intro D V Q y
  obtain ⟨_, ha⟩ := gfpi_admit_ok (k+1) e he
  obtain ⟨_, hb⟩ := gfpi_admit_ok t old ho
  obtain ⟨_, hc⟩ := gfpi_debit k e H
  obtain ⟨_, hu⟩ := gfpi_answer t old J d
  have l := Tree.gcFst (.fork D H) Q
  have hd := gfp6_first D H Q
  have pos := r15NetCompose_cost (r15NetCompose_cost hd (gfp6_tok (k+1) e)) (gfpk_pos_succ k)
  have sel := r15NetCompose_cost l hp
  have use := r15NetCompose_cost (gnpPairPrograms_exec sel (Tree.gcSnd (.fork D H) Q)) hu
  have keep := gnpPairPrograms_exec (r15NetCompose_cost l hc) (gfp6_tail D H Q)
  refine ⟨_, _, _, _, ha, hb, hc, hu, ?_⟩
  exact (gfpc_if_pass (r15NetCompose_cost hd ha) (gfpc_if_pass pos
    (gfpc_if_pass (r15NetCompose_cost sel hb) (gnpPairPrograms_exec use keep)))).cast (by omega)

theorem gfp6_use {j k t : Nat} {e old : gfpsData} {H : Tree}
    (he : gfpsInvariant e) (ho : gfpsInvariant old)
    (hat : gfp6At j (gfp6State (k+1) e H) = gfpiCode t old) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC (gfp6Use j) (.fork (gfp6State (k+1) e H) (r15NetProofPair J d))
      (.fork (gtBool (gfp6Test old J d)) (gfp6State k e H)) n := by
  obtain ⟨_, hp, _⟩ := gfp6_pick j (gfp6State (k+1) e H)
  rw [hat] at hp
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := gfp6_use_cost he ho hp J d
  exact ⟨_, h⟩

theorem gfp6_empty (j : Nat) (e : gfpsData) (he : gfpsInvariant e) (H Q : Tree) :
    let I := Tree.fork (gfp6State 0 e H) Q
    ∃ n, Tree.EvalC (gfp6Use j) I (.stem I) n := by
  intro I
  obtain ⟨_, ha⟩ := gfpi_admit_ok 0 e he
  have h := gfp6_first (gfpiCode 0 e) H Q
  have pos := r15NetCompose_cost (r15NetCompose_cost h (gfp6_tok 0 e)) gfpk_pos_zero
  exact ⟨_, gfpc_if_pass (r15NetCompose_cost h ha) (gfpc_if_refuse pos)⟩

def gfp6Ready (j : Nat) (D H : Tree) : Prop :=
  (∃ k e, D = gfpiCode (k+1) e ∧ gfpsInvariant e) ∧ gfpiAdmitted (gfp6At j (.fork D H))

/-- Complete paired-input classification. Malformed or absent selections
cannot borrow the live balance. No well-formedness of the tail is assumed. -/
theorem gfp6_use_total (j : Nat) (D H : Tree) (J : Judgement) (d : Deriv) :
    let I := Tree.fork (.fork D H) (r15NetProofPair J d)
    ∃ O n, Tree.EvalC (gfp6Use j) I O n ∧
      (∀ Y r, Tree.EvalC (gfp6Use j) I Y r → Y = O ∧ r = n) ∧
      (O = .stem I ↔ ¬ gfp6Ready j D H) := by
  intro I
  let Q := r15NetProofPair J d
  have good : gfp6Ready j D H → ∃ a S n, Tree.EvalC (gfp6Use j) I (.fork a S) n := by
    rintro ⟨⟨k, e, rfl, he⟩, t, o, h, ho⟩
    obtain ⟨_, h'⟩ := gfp6_use (j := j) (k := k) (H := H) he ho h J d
    exact ⟨_, _, _, h'⟩
  by_cases ok : gfp6Ready j D H
  · obtain ⟨_, _, _, h⟩ := good ok
    exact ⟨_, _, h, fun _ _ h' => h'.det h, (by simp [ok])⟩
  suffices ∃ n, Tree.EvalC (gfp6Use j) I (.stem I) n by
    obtain ⟨_, h⟩ := this
    exact ⟨_, _, h, fun _ _ h' => h'.det h, (by simp [ok])⟩
  obtain ⟨b, _, h, iffA⟩ := gfpi_admit_iff D
  have g := r15NetCompose_cost (gfp6_first D H Q) h
  cases b with
  | false => exact ⟨_, gfpc_if_refuse g⟩
  | true =>
    obtain ⟨k, e, rfl, he⟩ := iffA.mp rfl
    cases k with
    | zero => exact gfp6_empty j e he H Q
    | succ k =>
      let S := gfp6State (k+1) e H
      have pos := r15NetCompose_cost (r15NetCompose_cost (gfp6_first (gfpiCode (k+1) e) H Q)
        (gfp6_tok (k+1) e)) (gfpk_pos_succ k)
      obtain ⟨_, hp, _⟩ := gfp6_pick j S
      obtain ⟨v, _, hv, iffV⟩ := gfpi_admit_iff (gfp6At j S)
      have sel := r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst S Q) hp) hv
      cases v with
      | false => exact ⟨_, gfpc_if_pass g (gfpc_if_pass pos (gfpc_if_refuse sel))⟩
      | true => exact (ok ⟨⟨k, e, rfl, he⟩, iffV.mp rfl⟩).elim

end TreeCalculus.Gat

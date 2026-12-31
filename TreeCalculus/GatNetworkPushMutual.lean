/-
# Reciprocal receive, actual private changes, and same-run protected observation

A emits checked reduced evidence; B receives it into B's actual frame and
changes presentation. B's resulting installed checker reads its migrated
certificate to compute the response. A receives that actual response into A's
original retained frame and changes presentation. Both returned states remain
available, and both endpoint certificates are checked in their new vocabularies.

Not proved here: modal cooperation, equilibrium, arbitrary asynchronous
scheduling, monotone private growth, infinite resources or external communication equivalence.
This is a concrete two-sided change, not just one-sided repeated installation.
All continuation declarations in this module are UNCOMPILED.
-/
import TreeCalculus.GatNetworkPushReceive

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpRepeatRight (reply : Bool → Bool) : Tree :=
  gnpPairPrograms Tree.fstT
    (gfbComp gnpRepeatReceiveAndChange
      (gnpPairPrograms Tree.sndT (gfbComp (gnpRepeatEmit reply) Tree.fstT)))

def gnpRepeatLeft (reply : Bool → Bool) : Tree :=
  gnpPairPrograms
    (gfbComp gnpRepeatReceiveAndChange
      (gnpPairPrograms Tree.fstT (gfbComp (gnpRepeatEmit reply) Tree.sndT))) Tree.sndT

theorem gnpRepeat_right_exec (reply : Bool → Bool) (a b : gnpRepeatData) (m n : Nat)
    (ha : gnpRepeatInvariant a) (hb : gnpRepeatInvariant b) :
    ∃ e c k,
      Tree.EvalC (gnpRepeatEmit reply) (gnpRepeatDataCode m a) (gnpSourcePair (reply a.bit)) e ∧
      Tree.EvalC gnpRepeatIngest (.fork (gnpRepeatDataCode (n + 1) b) (gnpSourcePair (reply a.bit)))
        (gnpRepeatDataCode (n + 1) (gnpRepeatReceiveData b (reply a.bit))) c ∧
      Tree.EvalC gnpRepeatStep (gnpRepeatDataCode (n + 1) (gnpRepeatReceiveData b (reply a.bit)))
        (gnpRepeatDataCode n (gnpRepeatAdvance (gnpRepeatReceiveData b (reply a.bit)))) k ∧
      Tree.EvalC (gnpRepeatRight reply) (.fork (gnpRepeatDataCode m a) (gnpRepeatDataCode (n + 1) b))
        (.fork (gnpRepeatDataCode m a) (gnpRepeatDataCode n (gnpRepeatAdvance (gnpRepeatReceiveData b (reply a.bit)))))
        (e + c + k + 28) ∧
      gnpRepeatInvariant (gnpRepeatAdvance (gnpRepeatReceiveData b (reply a.bit))) := by
  obtain ⟨e, he⟩ := gnpRepeat_emit_exec reply a m ha
  obtain ⟨c, k, hc, hk, hr⟩ := gnpRepeat_receive_and_change b n (reply a.bit)
  have hm := r15NetCompose_cost (Tree.gcFst (gnpRepeatDataCode m a) (gnpRepeatDataCode (n + 1) b)) he
  have hp := gnpPairPrograms_exec
    (Tree.gcSnd (gnpRepeatDataCode m a) (gnpRepeatDataCode (n + 1) b)) hm
  have hu := r15NetCompose_cost hp hr
  exact ⟨e, c, k, he, hc, hk,
    (gnpPairPrograms_exec
      (Tree.gcFst (gnpRepeatDataCode m a) (gnpRepeatDataCode (n + 1) b)) hu).cast (by omega),
    gnpRepeat_advance_invariant _ (gnpRepeat_receive_invariant b hb (reply a.bit))⟩

theorem gnpRepeat_left_exec (reply : Bool → Bool) (a b : gnpRepeatData) (m n : Nat)
    (ha : gnpRepeatInvariant a) (hb : gnpRepeatInvariant b) :
    ∃ e c k,
      Tree.EvalC (gnpRepeatEmit reply) (gnpRepeatDataCode n b) (gnpSourcePair (reply b.bit)) e ∧
      Tree.EvalC gnpRepeatIngest (.fork (gnpRepeatDataCode (m + 1) a) (gnpSourcePair (reply b.bit)))
        (gnpRepeatDataCode (m + 1) (gnpRepeatReceiveData a (reply b.bit))) c ∧
      Tree.EvalC gnpRepeatStep (gnpRepeatDataCode (m + 1) (gnpRepeatReceiveData a (reply b.bit)))
        (gnpRepeatDataCode m (gnpRepeatAdvance (gnpRepeatReceiveData a (reply b.bit)))) k ∧
      Tree.EvalC (gnpRepeatLeft reply) (.fork (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode n b))
        (.fork (gnpRepeatDataCode m (gnpRepeatAdvance (gnpRepeatReceiveData a (reply b.bit)))) (gnpRepeatDataCode n b))
        (e + c + k + 31) ∧
      gnpRepeatInvariant (gnpRepeatAdvance (gnpRepeatReceiveData a (reply b.bit))) := by
  obtain ⟨e, he⟩ := gnpRepeat_emit_exec reply b n hb
  obtain ⟨c, k, hc, hk, hr⟩ := gnpRepeat_receive_and_change a m (reply b.bit)
  have hm := r15NetCompose_cost (Tree.gcSnd (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode n b)) he
  have hp := gnpPairPrograms_exec
    (Tree.gcFst (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode n b)) hm
  have hu := r15NetCompose_cost hp hr
  exact ⟨e, c, k, he, hc, hk,
    (gnpPairPrograms_exec hu
      (Tree.gcSnd (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode n b))).cast (by omega),
    gnpRepeat_advance_invariant _ (gnpRepeat_receive_invariant a ha (reply b.bit))⟩

def gnpRepeatReply (privateBit received : Bool) : Bool := if privateBit then !received else received

theorem gnpRepeat_reply_injective (privateBit : Bool) {a b : Bool}
    (h : gnpRepeatReply privateBit a = gnpRepeatReply privateBit b) : a = b := by
  cases privateBit <;> cases a <;> cases b <;> simp_all [gnpRepeatReply]

def gnpRepeatBResult (a b : gnpRepeatData) : gnpRepeatData :=
  gnpRepeatAdvance (gnpRepeatReceiveData b a.bit)

def gnpRepeatAResult (privateBit : Bool) (a b : gnpRepeatData) : gnpRepeatData :=
  gnpRepeatAdvance (gnpRepeatReceiveData a (gnpRepeatReply privateBit (gnpRepeatBResult a b).bit))

def gnpRepeatMutual (privateBit : Bool) : Tree :=
  gfbComp (gnpRepeatLeft (gnpRepeatReply privateBit)) (gnpRepeatRight id)

/-- B's actual post-change state is the second input of the left-directed
program. Its checked observation drives A's received certificate and change.
The two new endpoint checks below are not historical-provenance assertions. -/
theorem gnpRepeat_mutual_exec (privateBit : Bool) (a b : gnpRepeatData) (m n : Nat)
    (ha : gnpRepeatInvariant a) (hb : gnpRepeatInvariant b) :
    ∃ u v,
      Tree.EvalC (gnpRepeatRight id)
        (.fork (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode (n + 1) b))
        (.fork (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode n (gnpRepeatBResult a b))) u ∧
      Tree.EvalC (gnpRepeatLeft (gnpRepeatReply privateBit))
        (.fork (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode n (gnpRepeatBResult a b)))
        (.fork (gnpRepeatDataCode m (gnpRepeatAResult privateBit a b))
          (gnpRepeatDataCode n (gnpRepeatBResult a b))) v ∧
      Tree.EvalC (gnpRepeatMutual privateBit)
        (.fork (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode (n + 1) b))
        (.fork (gnpRepeatDataCode m (gnpRepeatAResult privateBit a b))
          (gnpRepeatDataCode n (gnpRepeatBResult a b))) (u + v + 2) ∧
      gnpRepeatInvariant (gnpRepeatAResult privateBit a b) ∧
      gnpRepeatInvariant (gnpRepeatBResult a b) ∧
      check (gnpRepeatPres (!a.phase)) (gnpReceivedJ (gnpRepeatReply privateBit a.bit))
        (gnpRepeatAResult privateBit a b).certificate = true ∧
      check (gnpRepeatPres (!b.phase)) (gnpReceivedJ a.bit) (gnpRepeatBResult a b).certificate = true := by
  obtain ⟨e1, c1, k1, _, _, _, hr, hb'⟩ := gnpRepeat_right_exec id a b (m + 1) n ha hb
  obtain ⟨e2, c2, k2, _, _, _, hl, ha'⟩ :=
    gnpRepeat_left_exec (gnpRepeatReply privateBit) a (gnpRepeatBResult a b) m n ha hb'
  exact ⟨e1 + c1 + k1 + 28, e2 + c2 + k2 + 31,
    hr, hl, r15NetCompose_cost hr hl, ha', hb', ha'.1, hb'.1⟩

theorem gnpRepeat_mutual_accounting (privateBit : Bool) (a b : gnpRepeatData) :
    (gnpRepeatAResult privateBit a b).history.length = a.history.length + 2 ∧
    (gnpRepeatBResult a b).history.length = b.history.length + 2 ∧
    (gnpRepeatAResult privateBit a b).phase = !a.phase ∧
    (gnpRepeatBResult a b).phase = !b.phase ∧
    (gnpRepeatAResult privateBit a b).bit = gnpRepeatReply privateBit a.bit ∧
    (gnpRepeatBResult a b).bit = a.bit := by
  simp [gnpRepeatAResult, gnpRepeatBResult, gnpRepeatAdvance, gnpRepeatReceiveData, List.length_cons]

def gnpRepeatMutualTwice (first second : Bool) : Tree :=
  gfbComp (gnpRepeatMutual second) (gnpRepeatMutual first)

/-- The next reciprocal round consumes both complete returned states. Its
allowances are their actual predecessors; neither endpoint is reset to a seed.
Each round contains extension or retraction, so two rounds return the private
vocabularies to their starting shapes while retaining four actual old proofs. -/
theorem gnpRepeat_mutual_twice (first second : Bool) (a b : gnpRepeatData) (m n : Nat)
    (ha : gnpRepeatInvariant a) (hb : gnpRepeatInvariant b) :
    let a1 := gnpRepeatAResult first a b
    let b1 := gnpRepeatBResult a b
    let a2 := gnpRepeatAResult second a1 b1
    let b2 := gnpRepeatBResult a1 b1
    ∃ u v,
      Tree.EvalC (gnpRepeatMutual first)
        (.fork (gnpRepeatDataCode (m + 2) a) (gnpRepeatDataCode (n + 2) b))
        (.fork (gnpRepeatDataCode (m + 1) a1) (gnpRepeatDataCode (n + 1) b1)) u ∧
      Tree.EvalC (gnpRepeatMutual second)
        (.fork (gnpRepeatDataCode (m + 1) a1) (gnpRepeatDataCode (n + 1) b1))
        (.fork (gnpRepeatDataCode m a2) (gnpRepeatDataCode n b2)) v ∧
      Tree.EvalC (gnpRepeatMutualTwice first second)
        (.fork (gnpRepeatDataCode (m + 2) a) (gnpRepeatDataCode (n + 2) b))
        (.fork (gnpRepeatDataCode m a2) (gnpRepeatDataCode n b2)) (u + v + 2) ∧
      gnpRepeatInvariant a2 ∧ gnpRepeatInvariant b2 ∧
      a2.phase = a.phase ∧ b2.phase = b.phase ∧
      a2.history.length = a.history.length + 4 ∧ b2.history.length = b.history.length + 4 := by
  dsimp only
  obtain ⟨u1, v1, _, _, h1, ha1, hb1, _, _⟩ :=
    gnpRepeat_mutual_exec first a b (m + 1) (n + 1) ha hb
  obtain ⟨u2, v2, _, _, h2, ha2, hb2, _, _⟩ :=
    gnpRepeat_mutual_exec second (gnpRepeatAResult first a b) (gnpRepeatBResult a b) m n ha1 hb1
  refine ⟨u1 + v1 + 2, u2 + v2 + 2, h1, h2, r15NetCompose_cost h1 h2, ha2, hb2, ?_⟩
  simp [gnpRepeatAResult, gnpRepeatBResult, gnpRepeatAdvance, gnpRepeatReceiveData, List.length_cons]

def gnpRepeatObserveBoth : Tree :=
  gnpPairPrograms (gfbComp gnpRepeatObserveCurrent Tree.fstT) (gfbComp gnpRepeatObserveCurrent Tree.sndT)

theorem gnpRepeat_observe_both (a b : gnpRepeatData) (m n : Nat)
    (ha : gnpRepeatInvariant a) (hb : gnpRepeatInvariant b) :
    ∃ u v, Tree.EvalC gnpRepeatObserveBoth (.fork (gnpRepeatDataCode m a) (gnpRepeatDataCode n b))
      (.fork (gnpAnswer a.bit) (gnpAnswer b.bit)) (u + v + 18) := by
  obtain ⟨u, hu⟩ := gnpRepeat_observe_current a.phase a.bit m a.certificate a.history ha.1
  obtain ⟨v, hv⟩ := gnpRepeat_observe_current b.phase b.bit n b.certificate b.history hb.1
  have hl := r15NetCompose_cost (Tree.gcFst (gnpRepeatDataCode m a) (gnpRepeatDataCode n b)) hu
  have hr := r15NetCompose_cost (Tree.gcSnd (gnpRepeatDataCode m a) (gnpRepeatDataCode n b)) hv
  exact ⟨u + gnpTaskCost a.bit + 74, v + gnpTaskCost b.bit + 74,
    (gnpPairPrograms_exec hl hr).cast (by omega)⟩

def gnpRepeatMutualObserved (privateBit : Bool) : Tree := gfbComp gnpRepeatObserveBoth (gnpRepeatMutual privateBit)

def gnpRepeatMutualAnswer (privateBit bit : Bool) : Tree :=
  .fork (gnpAnswer (gnpRepeatReply privateBit bit)) (gnpAnswer bit)

/-- One same-run two-sided observation theorem, retaining its actual
intermediate pair of returned states as an explicit operational cut. -/
theorem gnpRepeat_mutual_observed (privateBit : Bool) (a b : gnpRepeatData) (m n : Nat)
    (ha : gnpRepeatInvariant a) (hb : gnpRepeatInvariant b) :
    ∃ k w,
      Tree.EvalC (gnpRepeatMutual privateBit)
        (.fork (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode (n + 1) b))
        (.fork (gnpRepeatDataCode m (gnpRepeatAResult privateBit a b))
          (gnpRepeatDataCode n (gnpRepeatBResult a b))) k ∧
      Tree.EvalC gnpRepeatObserveBoth
        (.fork (gnpRepeatDataCode m (gnpRepeatAResult privateBit a b))
          (gnpRepeatDataCode n (gnpRepeatBResult a b))) (gnpRepeatMutualAnswer privateBit a.bit) w ∧
      Tree.EvalC (gnpRepeatMutualObserved privateBit)
        (.fork (gnpRepeatDataCode (m + 1) a) (gnpRepeatDataCode (n + 1) b))
        (gnpRepeatMutualAnswer privateBit a.bit) (k + w + 2) := by
  obtain ⟨u, v, _, _, hm, ha', hb', _, _⟩ := gnpRepeat_mutual_exec privateBit a b m n ha hb
  obtain ⟨x, y, ho⟩ := gnpRepeat_observe_both (gnpRepeatAResult privateBit a b) (gnpRepeatBResult a b) m n ha' hb'
  exact ⟨u + v + 2, x + y + 18, hm, ho, r15NetCompose_cost hm ho⟩

theorem gnpRepeat_mutual_nonconstant (privateBit : Bool) :
    gnpRepeatMutualAnswer privateBit false ≠ gnpRepeatMutualAnswer privateBit true := by
  intro h
  have hh := congrArg (fun t => match t with | .fork _ r => r | _ => .leaf) h
  have hb := gnpAnswer_injective hh
  cases hb

def gnpRepeatPrivatePair : Tree := r15NetProofPair gnpRepeatPrivateJ gnpSourceD

def gnpRepeatCheckPrivate : Tree :=
  gfbComp gnpRepeatUseReceipt (gnpPairPrograms Tree.idT (.fork .leaf gnpRepeatPrivatePair))

theorem gnpRepeat_check_private (s : gnpRepeatData) (tokens : Nat) :
    ∃ u, Tree.EvalC gnpRepeatCheckPrivate (gnpRepeatDataCode tokens s) (gtBool s.phase) (u + 53) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres s.phase)
    gnpForeignMorph (gnpRepeatForeignDs s.phase) gnpRepeatPrivateJ gnpSourceD
  rw [gnpRepeat_private_check s.phase] at hu
  have hp := gnpPairPrograms_exec (gtiI_run (gnpRepeatDataCode tokens s))
    (Tree.EvalC.k gnpRepeatPrivatePair (gnpRepeatDataCode tokens s))
  exact ⟨u, (r15NetCompose_cost hp
    (gnpRepeat_use_receipt s.phase s.bit tokens s.certificate s.history hu)).cast (by omega)⟩

def gnpRepeatPrivateBoth : Tree :=
  gnpPairPrograms (gfbComp gnpRepeatCheckPrivate Tree.fstT) (gfbComp gnpRepeatCheckPrivate Tree.sndT)

theorem gnpRepeat_private_both (a b : gnpRepeatData) (m n : Nat) :
    ∃ k, Tree.EvalC gnpRepeatPrivateBoth (.fork (gnpRepeatDataCode m a) (gnpRepeatDataCode n b))
      (.fork (gtBool a.phase) (gtBool b.phase)) k := by
  obtain ⟨u, hu⟩ := gnpRepeat_check_private a m
  obtain ⟨v, hv⟩ := gnpRepeat_check_private b n
  exact ⟨_, gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gnpRepeatDataCode m a) (gnpRepeatDataCode n b)) hu)
    (r15NetCompose_cost (Tree.gcSnd (gnpRepeatDataCode m a) (gnpRepeatDataCode n b)) hv)⟩

def gnpRepeatInspectBoth : Tree := gnpPairPrograms gnpRepeatObserveBoth gnpRepeatPrivateBoth

def gnpRepeatMutualInspected (privateBit : Bool) : Tree :=
  gfbComp gnpRepeatInspectBoth (gnpRepeatMutual privateBit)

/-- Heterogeneous opposite starting presentations both really change.
The same run exhibits the nonconstant protected result and then reads the
actual installed checkers: A has gained the private constant; B has retracted
it. Neither endpoint validity nor private capability is inferred from labels. -/
theorem gnpRepeat_mutual_private_effect (privateBit bit other : Bool) (m n : Nat) :
    ∃ k, Tree.EvalC (gnpRepeatMutualInspected privateBit)
      (.fork (gnpRepeatDataCode (m + 1) (gnpRepeatSeed false bit))
        (gnpRepeatDataCode (n + 1) (gnpRepeatSeed true other)))
      (.fork (gnpRepeatMutualAnswer privateBit bit) (.fork Tree.tt Tree.ff)) k := by
  let a := gnpRepeatSeed false bit
  let b := gnpRepeatSeed true other
  have ha := gnpRepeat_seed_valid false bit
  have hb := gnpRepeat_seed_valid true other
  obtain ⟨u, v, _, _, hm, ha', hb', _, _⟩ := gnpRepeat_mutual_exec privateBit a b m n ha hb
  obtain ⟨x, y, ho⟩ := gnpRepeat_observe_both (gnpRepeatAResult privateBit a b) (gnpRepeatBResult a b) m n ha' hb'
  obtain ⟨p, hp⟩ := gnpRepeat_private_both (gnpRepeatAResult privateBit a b) (gnpRepeatBResult a b) m n
  exact ⟨_, r15NetCompose_cost hm (gnpPairPrograms_exec ho hp)⟩

def gnpRepeatMutualWithBefore (privateBit : Bool) : Tree :=
  gnpPairPrograms gnpRepeatPrivateBoth (gnpRepeatMutualInspected privateBit)

/-- One execution observes the old and new installed checker capabilities,
as well as the protected result of the reciprocal changes. Private observation
is read-only; the changing branch consumes its original allowances once. -/
theorem gnpRepeat_mutual_private_change (privateBit bit other : Bool) (m n : Nat) :
    ∃ k, Tree.EvalC (gnpRepeatMutualWithBefore privateBit)
      (.fork (gnpRepeatDataCode (m + 1) (gnpRepeatSeed false bit))
        (gnpRepeatDataCode (n + 1) (gnpRepeatSeed true other)))
      (.fork (.fork Tree.ff Tree.tt)
        (.fork (gnpRepeatMutualAnswer privateBit bit) (.fork Tree.tt Tree.ff))) k := by
  obtain ⟨u, hu⟩ := gnpRepeat_private_both (gnpRepeatSeed false bit) (gnpRepeatSeed true other) (m + 1) (n + 1)
  obtain ⟨v, hv⟩ := gnpRepeat_mutual_private_effect privateBit bit other m n
  exact ⟨u + v + 5, gnpPairPrograms_exec hu hv⟩

end Gat
end TreeCalculus

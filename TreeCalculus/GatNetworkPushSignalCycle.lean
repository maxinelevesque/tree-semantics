/-
# A concrete three-context cycle of message-selected formation

The three requests are independent data. A's checked request selects B's
capability; B's actual returned state revalidates B's retained request before
it selects C's capability; C does the same before selecting A's capability.
All three actual returned states are retained and their installed checkers
and capability programs are subsequently used. Each allowance loses one.

The compatibility condition is specified by private term derivability, not
an assumed correctness field. It is identified with actual task queries to
these returned checkers, and realized by this same concrete execution.

The programs are fixed across all eight request triples. Their product state
is an operational composition device, not permission for a local receiver to
inspect other raw private states. Local erasure necessity retains the earlier
one-shot mailbox boundary; a central raw-state controller is outside it.

Not proved here: repeated installation into an already Signal-installed
presentation, parity/holonomy obstruction, modal strategic cooperation,
unrestricted controller necessity, timing secrecy, physical linear resources,
private-fact truth, convergence or an external communication adapter. New source UNCOMPILED.
All fourteen previously checked modules remain frozen.
-/
import TreeCalculus.GatNetworkPushSignalReciprocal

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpSignalTriple (a b c : Tree) : Tree := .fork a (.fork b c)

def gnpSignalTripleA : Tree := Tree.fstT
def gnpSignalTripleB : Tree := gfbComp Tree.fstT Tree.sndT
def gnpSignalTripleC : Tree := gfbComp Tree.sndT Tree.sndT

theorem gnpSignal_triple_a (a b c : Tree) :
    Tree.EvalC gnpSignalTripleA (gnpSignalTriple a b c) a 3 := Tree.gcFst _ _

theorem gnpSignal_triple_b (a b c : Tree) :
    Tree.EvalC gnpSignalTripleB (gnpSignalTriple a b c) b 11 :=
  r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)

theorem gnpSignal_triple_c (a b c : Tree) :
    Tree.EvalC gnpSignalTripleC (gnpSignalTriple a b c) c 14 :=
  r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)

/-- The checked reply cuts for the actual result of a peer's installation.
The archived certificate's origin label alone does not prove target validity. -/
theorem gnpSignal_peer_reply (p : gnpSignalPeer) (received : Bool) (tokens : Nat)
    (hp : gnpSignalPeerValid p) :
    ∃ x y k,
      Tree.EvalC gnpSignalReplyTransport
        (gnpSignalDataCode tokens (gnpSignalPeerResult p received))
        (r15NetProofPair (gnpReceivedJ p.request) (gnpSignalD received p.request p.certificate)) x ∧
      Tree.EvalC gnpSignalReplyCheck
        (.fork (r15NetProofPair (gnpReceivedJ p.request) (gnpSignalD received p.request p.certificate))
          (gnpSignalDataCode tokens (gnpSignalPeerResult p received))) Tree.tt y ∧
      Tree.EvalC gnpSignalReply (gnpSignalDataCode tokens (gnpSignalPeerResult p received))
        (gnpSourcePair p.request) k ∧
      check (gnpSignalPres received) (gnpReceivedJ p.request)
        (gnpSignalD received p.request p.certificate) = true :=
  gnpSignal_reply_exec received received p.request tokens
    (gnpSignalD received received (gnpRepeatReceivedD false received)) p.certificate
    (false, received, gnpRepeatReceivedD false received) p.history hp.1

def gnpSignalCycleAB : Tree :=
  gnpPairPrograms gnpSignalTripleA
    (gnpPairPrograms
      (gfbComp gnpSignalIngress
        (gnpPairPrograms gnpSignalTripleB (gfbComp (gnpRepeatEmit id) gnpSignalTripleA)))
      gnpSignalTripleC)

def gnpSignalCycleBC : Tree :=
  gnpPairPrograms gnpSignalTripleA
    (gnpPairPrograms gnpSignalTripleB
      (gfbComp gnpSignalIngress
        (gnpPairPrograms gnpSignalTripleC (gfbComp gnpSignalReply gnpSignalTripleB))))

def gnpSignalCycleCA : Tree :=
  gnpPairPrograms
    (gfbComp gnpSignalIngress
      (gnpPairPrograms gnpSignalTripleA (gfbComp gnpSignalReply gnpSignalTripleC)))
    (gnpPairPrograms gnpSignalTripleB gnpSignalTripleC)

def gnpSignalCycle : Tree := gfbComp gnpSignalCycleCA (gfbComp gnpSignalCycleBC gnpSignalCycleAB)

def gnpSignalCycle0 (a b c : gnpSignalPeer) (m n p : Nat) : Tree :=
  gnpSignalTriple (gnpSignalPeerCode (m + 1) a) (gnpSignalPeerCode (n + 1) b)
    (gnpSignalPeerCode (p + 1) c)

def gnpSignalCycle1 (a b c : gnpSignalPeer) (m n p : Nat) : Tree :=
  gnpSignalTriple (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request))
    (gnpSignalPeerCode (p + 1) c)

def gnpSignalCycle2 (a b c : gnpSignalPeer) (m n p : Nat) : Tree :=
  gnpSignalTriple (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request))
    (gnpSignalDataCode p (gnpSignalPeerResult c b.request))

def gnpSignalCycle3 (a b c : gnpSignalPeer) (m n p : Nat) : Tree :=
  gnpSignalTriple (gnpSignalDataCode m (gnpSignalPeerResult a c.request))
    (gnpSignalDataCode n (gnpSignalPeerResult b a.request))
    (gnpSignalDataCode p (gnpSignalPeerResult c b.request))

theorem gnpSignal_cycle_ab (a b c : gnpSignalPeer) (m n p : Nat)
    (ha : gnpSignalPeerValid a) :
    ∃ e x,
      Tree.EvalC (gnpRepeatEmit id) (gnpSignalPeerCode (m + 1) a) (gnpSourcePair a.request) e ∧
      Tree.EvalC gnpSignalIngress (.fork (gnpSignalPeerCode (n + 1) b) (gnpSourcePair a.request))
        (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) x ∧
      Tree.EvalC gnpSignalCycleAB (gnpSignalCycle0 a b c m n p)
        (gnpSignalCycle1 a b c m n p) (e + x + 50) := by
  obtain ⟨e, he⟩ := gnpRepeat_emit_exec id (gnpSignalPeerOld a) (m + 1) ha
  obtain ⟨d, x, _, hx⟩ := gnpSignal_peer_receive b n a.request
  have hA := gnpSignal_triple_a (gnpSignalPeerCode (m + 1) a)
    (gnpSignalPeerCode (n + 1) b) (gnpSignalPeerCode (p + 1) c)
  have hB := gnpSignal_triple_b (gnpSignalPeerCode (m + 1) a)
    (gnpSignalPeerCode (n + 1) b) (gnpSignalPeerCode (p + 1) c)
  have hC := gnpSignal_triple_c (gnpSignalPeerCode (m + 1) a)
    (gnpSignalPeerCode (n + 1) b) (gnpSignalPeerCode (p + 1) c)
  have hm := r15NetCompose_cost hA he
  have hp := gnpPairPrograms_exec hB hm
  have hr := r15NetCompose_cost hp hx
  exact ⟨e, x, he, hx, (gnpPairPrograms_exec hA (gnpPairPrograms_exec hr hC)).cast (by omega)⟩

theorem gnpSignal_cycle_bc (a b c : gnpSignalPeer) (m n p : Nat)
    (hb : gnpSignalPeerValid b) :
    ∃ e x,
      Tree.EvalC gnpSignalReply (gnpSignalDataCode n (gnpSignalPeerResult b a.request))
        (gnpSourcePair b.request) e ∧
      Tree.EvalC gnpSignalIngress (.fork (gnpSignalPeerCode (p + 1) c) (gnpSourcePair b.request))
        (gnpSignalDataCode p (gnpSignalPeerResult c b.request)) x ∧
      Tree.EvalC gnpSignalCycleBC (gnpSignalCycle1 a b c m n p)
        (gnpSignalCycle2 a b c m n p) (e + x + 58) := by
  obtain ⟨u, v, e, _, _, he, _⟩ := gnpSignal_peer_reply b a.request n hb
  obtain ⟨d, x, _, hx⟩ := gnpSignal_peer_receive c p b.request
  have hA := gnpSignal_triple_a (gnpSignalPeerCode (m + 1) a)
    (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) (gnpSignalPeerCode (p + 1) c)
  have hB := gnpSignal_triple_b (gnpSignalPeerCode (m + 1) a)
    (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) (gnpSignalPeerCode (p + 1) c)
  have hC := gnpSignal_triple_c (gnpSignalPeerCode (m + 1) a)
    (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) (gnpSignalPeerCode (p + 1) c)
  have hm := r15NetCompose_cost hB he
  have hp := gnpPairPrograms_exec hC hm
  have hr := r15NetCompose_cost hp hx
  exact ⟨e, x, he, hx, (gnpPairPrograms_exec hA (gnpPairPrograms_exec hB hr)).cast (by omega)⟩

theorem gnpSignal_cycle_ca (a b c : gnpSignalPeer) (m n p : Nat)
    (hc : gnpSignalPeerValid c) :
    ∃ e x,
      Tree.EvalC gnpSignalReply (gnpSignalDataCode p (gnpSignalPeerResult c b.request))
        (gnpSourcePair c.request) e ∧
      Tree.EvalC gnpSignalIngress (.fork (gnpSignalPeerCode (m + 1) a) (gnpSourcePair c.request))
        (gnpSignalDataCode m (gnpSignalPeerResult a c.request)) x ∧
      Tree.EvalC gnpSignalCycleCA (gnpSignalCycle2 a b c m n p)
        (gnpSignalCycle3 a b c m n p) (e + x + 61) := by
  obtain ⟨u, v, e, _, _, he, _⟩ := gnpSignal_peer_reply c b.request p hc
  obtain ⟨d, x, _, hx⟩ := gnpSignal_peer_receive a m c.request
  have hA := gnpSignal_triple_a (gnpSignalPeerCode (m + 1) a)
    (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) (gnpSignalDataCode p (gnpSignalPeerResult c b.request))
  have hB := gnpSignal_triple_b (gnpSignalPeerCode (m + 1) a)
    (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) (gnpSignalDataCode p (gnpSignalPeerResult c b.request))
  have hC := gnpSignal_triple_c (gnpSignalPeerCode (m + 1) a)
    (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) (gnpSignalDataCode p (gnpSignalPeerResult c b.request))
  have hm := r15NetCompose_cost hC he
  have hp := gnpPairPrograms_exec hA hm
  have hr := r15NetCompose_cost hp hx
  exact ⟨e, x, he, hx, (gnpPairPrograms_exec hr (gnpPairPrograms_exec hB hC)).cast (by omega)⟩

/-- The actual output of each stage is the next stage's actual input.
B and C send from the states just installed, without restoring an allowance. -/
theorem gnpSignal_cycle_exec (a b c : gnpSignalPeer) (m n p : Nat)
    (ha : gnpSignalPeerValid a) (hb : gnpSignalPeerValid b) (hc : gnpSignalPeerValid c) :
    ∃ u v w,
      Tree.EvalC gnpSignalCycleAB (gnpSignalCycle0 a b c m n p) (gnpSignalCycle1 a b c m n p) u ∧
      Tree.EvalC gnpSignalCycleBC (gnpSignalCycle1 a b c m n p) (gnpSignalCycle2 a b c m n p) v ∧
      Tree.EvalC gnpSignalCycleCA (gnpSignalCycle2 a b c m n p) (gnpSignalCycle3 a b c m n p) w ∧
      Tree.EvalC gnpSignalCycle (gnpSignalCycle0 a b c m n p) (gnpSignalCycle3 a b c m n p)
        (u + v + w + 4) ∧
      gnpSignalInvariant (gnpSignalPeerResult a c.request) ∧
      gnpSignalInvariant (gnpSignalPeerResult b a.request) ∧
      gnpSignalInvariant (gnpSignalPeerResult c b.request) := by
  obtain ⟨e1, x1, _, _, h1⟩ := gnpSignal_cycle_ab a b c m n p ha
  obtain ⟨e2, x2, _, _, h2⟩ := gnpSignal_cycle_bc a b c m n p hb
  obtain ⟨e3, x3, _, _, h3⟩ := gnpSignal_cycle_ca a b c m n p hc
  exact ⟨e1 + x1 + 50, e2 + x2 + 58, e3 + x3 + 61, h1, h2, h3,
    (r15NetCompose_cost (r15NetCompose_cost h1 h2) h3).cast (by omega),
    gnpSignal_peer_result_valid a c.request ha, gnpSignal_peer_result_valid b a.request hb,
    gnpSignal_peer_result_valid c b.request hc⟩

theorem gnpSignal_cycle_accounting (a b c : gnpSignalPeer) :
    (gnpSignalPeerResult a c.request).choice = c.request ∧
    (gnpSignalPeerResult b a.request).choice = a.request ∧
    (gnpSignalPeerResult c b.request).choice = b.request ∧
    (gnpSignalPeerResult a c.request).history.length = a.history.length + 2 ∧
    (gnpSignalPeerResult b a.request).history.length = b.history.length + 2 ∧
    (gnpSignalPeerResult c b.request).history.length = c.history.length + 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def gnpSignalCycleInspect : Tree :=
  gnpPairPrograms (gfbComp gnpSignalInspect gnpSignalTripleA)
    (gnpPairPrograms (gfbComp gnpSignalInspect gnpSignalTripleB)
      (gfbComp gnpSignalInspect gnpSignalTripleC))

theorem gnpSignal_cycle_inspect (a b c : gnpSignalData) (m n p : Nat)
    (ha : gnpSignalInvariant a) (hb : gnpSignalInvariant b) (hc : gnpSignalInvariant c) :
    ∃ k, Tree.EvalC gnpSignalCycleInspect
      (gnpSignalTriple (gnpSignalDataCode m a) (gnpSignalDataCode n b) (gnpSignalDataCode p c))
      (gnpSignalTriple (.fork (gnpAnswer a.bit) (gnpSignalPrivatePair a.choice))
        (.fork (gnpAnswer b.bit) (gnpSignalPrivatePair b.choice))
        (.fork (gnpAnswer c.bit) (gnpSignalPrivatePair c.choice))) k := by
  obtain ⟨u1, v1, h1⟩ := gnpSignal_inspect_exec a m ha
  obtain ⟨u2, v2, h2⟩ := gnpSignal_inspect_exec b n hb
  obtain ⟨u3, v3, h3⟩ := gnpSignal_inspect_exec c p hc
  have hA := gnpSignal_triple_a (gnpSignalDataCode m a) (gnpSignalDataCode n b) (gnpSignalDataCode p c)
  have hB := gnpSignal_triple_b (gnpSignalDataCode m a) (gnpSignalDataCode n b) (gnpSignalDataCode p c)
  have hC := gnpSignal_triple_c (gnpSignalDataCode m a) (gnpSignalDataCode n b) (gnpSignalDataCode p c)
  exact ⟨_, gnpPairPrograms_exec (r15NetCompose_cost hA h1)
    (gnpPairPrograms_exec (r15NetCompose_cost hB h2) (r15NetCompose_cost hC h3))⟩

def gnpSignalCycleObserved : Tree := gfbComp gnpSignalCycleInspect gnpSignalCycle

def gnpSignalCycleAnswer (a b c : Bool) : Tree :=
  gnpSignalTriple (gnpSignalAnswer c) (gnpSignalAnswer a) (gnpSignalAnswer b)

theorem gnpSignal_cycle_full (a b c : Bool) (m n p : Nat) :
    ∃ k w,
      Tree.EvalC gnpSignalCycle
        (gnpSignalCycle0 (gnpSignalPeerSeed a) (gnpSignalPeerSeed b) (gnpSignalPeerSeed c) m n p)
        (gnpSignalCycle3 (gnpSignalPeerSeed a) (gnpSignalPeerSeed b) (gnpSignalPeerSeed c) m n p) k ∧
      Tree.EvalC gnpSignalCycleObserved
        (gnpSignalCycle0 (gnpSignalPeerSeed a) (gnpSignalPeerSeed b) (gnpSignalPeerSeed c) m n p)
        (gnpSignalCycleAnswer a b c) (k + w + 2) := by
  obtain ⟨u, v, t, _, _, _, hm, ha, hb, hc⟩ := gnpSignal_cycle_exec
    (gnpSignalPeerSeed a) (gnpSignalPeerSeed b) (gnpSignalPeerSeed c) m n p
    (gnpSignal_peer_seed_valid a) (gnpSignal_peer_seed_valid b) (gnpSignal_peer_seed_valid c)
  obtain ⟨w, hw⟩ := gnpSignal_cycle_inspect _ _ _ m n p ha hb hc
  exact ⟨u + v + t + 4, w, hm, r15NetCompose_cost hm hw⟩

theorem gnpSignal_cycle_nonconstant_a (b c : Bool) :
    gnpSignalCycleAnswer false b c ≠ gnpSignalCycleAnswer true b c := by
  intro he
  have hh := congrArg (fun t => match t with | .fork _ (.fork r _) => r | _ => .leaf) he
  exact gnpSignal_answer_nonconstant hh

theorem gnpSignal_cycle_nonconstant_b (a c : Bool) :
    gnpSignalCycleAnswer a false c ≠ gnpSignalCycleAnswer a true c := by
  intro he
  have hh := congrArg (fun t => match t with | .fork _ (.fork _ r) => r | _ => .leaf) he
  exact gnpSignal_answer_nonconstant hh

theorem gnpSignal_cycle_nonconstant_c (a b : Bool) :
    gnpSignalCycleAnswer a b false ≠ gnpSignalCycleAnswer a b true := by
  intro he
  have hh := congrArg (fun t => match t with | .fork r _ => r | _ => .leaf) he
  exact gnpSignal_answer_nonconstant hh

/-- Independent task specification: the predecessor's requested private
term must be derivable in the installed local presentation. -/
def gnpSignalCycleTask (a b c : Bool) (sa sb sc : gnpSignalData) : Prop :=
  Derivable (gnpSignalPres sa.choice) (gnpSignalPrivateJ c) ∧
  Derivable (gnpSignalPres sb.choice) (gnpSignalPrivateJ a) ∧
  Derivable (gnpSignalPres sc.choice) (gnpSignalPrivateJ b)

def gnpSignalCycleCheckedTask (a b c : Bool) (sa sb sc : gnpSignalData) (m n p : Nat) : Prop :=
  (∃ k, Tree.EvalC (gnpSignalRequest c) (gnpSignalDataCode m sa) Tree.tt k) ∧
  (∃ k, Tree.EvalC (gnpSignalRequest a) (gnpSignalDataCode n sb) Tree.tt k) ∧
  (∃ k, Tree.EvalC (gnpSignalRequest b) (gnpSignalDataCode p sc) Tree.tt k)

theorem gnpSignal_cycle_task_iff (a b c : Bool) (sa sb sc : gnpSignalData) :
    gnpSignalCycleTask a b c sa sb sc ↔ sa.choice = c ∧ sb.choice = a ∧ sc.choice = b := by
  unfold gnpSignalCycleTask
  rw [gnpSignal_private_derivable_iff, gnpSignal_private_derivable_iff, gnpSignal_private_derivable_iff]

/-- Native checking is identified with the independent compatibility task,
at these very returned states; no endpoint correctness premise is used. -/
theorem gnpSignal_cycle_extracted_iff (a b c : Bool) (sa sb sc : gnpSignalData) (m n p : Nat) :
    gnpSignalCycleCheckedTask a b c sa sb sc m n p ↔ gnpSignalCycleTask a b c sa sb sc := by
  unfold gnpSignalCycleCheckedTask
  rw [gnpSignal_request_iff, gnpSignal_request_iff, gnpSignal_request_iff,
    gnpSignal_cycle_task_iff]

theorem gnpSignal_cycle_realizes_task (a b c : gnpSignalPeer) (m n p : Nat) :
    gnpSignalCycleTask a.request b.request c.request
      (gnpSignalPeerResult a c.request) (gnpSignalPeerResult b a.request) (gnpSignalPeerResult c b.request) ∧
    gnpSignalCycleCheckedTask a.request b.request c.request
      (gnpSignalPeerResult a c.request) (gnpSignalPeerResult b a.request) (gnpSignalPeerResult c b.request) m n p := by
  have ht : gnpSignalCycleTask a.request b.request c.request
      (gnpSignalPeerResult a c.request) (gnpSignalPeerResult b a.request) (gnpSignalPeerResult c b.request) :=
    (gnpSignal_cycle_task_iff _ _ _ _ _ _).2 ⟨rfl, rfl, rfl⟩
  exact ⟨ht, (gnpSignal_cycle_extracted_iff _ _ _ _ _ _ m n p).2 ht⟩

/-- The task labels enter only in this post-provisioning observer. The
formation program gnpSignalCycle has no task-label or world parameters. -/
def gnpSignalCycleQueries (a b c : Bool) : Tree :=
  gnpPairPrograms (gfbComp (gnpSignalRequest c) gnpSignalTripleA)
    (gnpPairPrograms (gfbComp (gnpSignalRequest a) gnpSignalTripleB)
      (gfbComp (gnpSignalRequest b) gnpSignalTripleC))

theorem gnpSignal_cycle_queries (a b c : Bool) (sa sb sc : gnpSignalData) (m n p : Nat)
    (ht : gnpSignalCycleTask a b c sa sb sc) :
    ∃ k, Tree.EvalC (gnpSignalCycleQueries a b c)
      (gnpSignalTriple (gnpSignalDataCode m sa) (gnpSignalDataCode n sb) (gnpSignalDataCode p sc))
      (gnpSignalTriple Tree.tt Tree.tt Tree.tt) k := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ :=
    (gnpSignal_cycle_extracted_iff a b c sa sb sc m n p).2 ht
  have hA := gnpSignal_triple_a (gnpSignalDataCode m sa) (gnpSignalDataCode n sb) (gnpSignalDataCode p sc)
  have hB := gnpSignal_triple_b (gnpSignalDataCode m sa) (gnpSignalDataCode n sb) (gnpSignalDataCode p sc)
  have hC := gnpSignal_triple_c (gnpSignalDataCode m sa) (gnpSignalDataCode n sb) (gnpSignalDataCode p sc)
  exact ⟨_, gnpPairPrograms_exec (r15NetCompose_cost hA hu)
    (gnpPairPrograms_exec (r15NetCompose_cost hB hv) (r15NetCompose_cost hC hw))⟩

def gnpSignalCycleTerminal (a b c : Bool) : Tree :=
  gfbComp (gnpPairPrograms gnpSignalCycleInspect (gnpSignalCycleQueries a b c)) gnpSignalCycle

/-- A single concrete run installs all three capabilities, uses their actual
programs, observes the nonconstant protected interface and checks the three
independently specified private tasks at exactly those returned states. -/
theorem gnpSignal_cycle_terminal (a b c : gnpSignalPeer) (m n p : Nat)
    (ha : gnpSignalPeerValid a) (hb : gnpSignalPeerValid b) (hc : gnpSignalPeerValid c) :
    ∃ k w,
      Tree.EvalC gnpSignalCycle (gnpSignalCycle0 a b c m n p) (gnpSignalCycle3 a b c m n p) k ∧
      Tree.EvalC (gnpSignalCycleTerminal a.request b.request c.request) (gnpSignalCycle0 a b c m n p)
        (.fork (gnpSignalCycleAnswer a.request b.request c.request)
          (gnpSignalTriple Tree.tt Tree.tt Tree.tt)) (k + w + 2) ∧
      gnpSignalCycleTask a.request b.request c.request
        (gnpSignalPeerResult a c.request) (gnpSignalPeerResult b a.request) (gnpSignalPeerResult c b.request) := by
  obtain ⟨u, v, t, _, _, _, hm, hiA, hiB, hiC⟩ := gnpSignal_cycle_exec a b c m n p ha hb hc
  obtain ⟨o, ho⟩ := gnpSignal_cycle_inspect _ _ _ m n p hiA hiB hiC
  obtain ⟨ht, _⟩ := gnpSignal_cycle_realizes_task a b c m n p
  obtain ⟨q, hq⟩ := gnpSignal_cycle_queries _ _ _ _ _ _ m n p ht
  exact ⟨u + v + t + 4, o + q + 5, hm,
    r15NetCompose_cost hm (gnpPairPrograms_exec ho hq), ht⟩

/-- An inhabited mixed request triple produces genuinely incompatible
private signatures: A's actual checker rejects C's private task and vice versa.
Both still accept their respective required tasks by cycle_terminal. -/
theorem gnpSignal_cycle_mixed_rejection (m p : Nat) :
    ¬ (∃ k, Tree.EvalC (gnpSignalRequest true)
      (gnpSignalDataCode m (gnpSignalPeerResult (gnpSignalPeerSeed false) false)) Tree.tt k) ∧
    ¬ (∃ k, Tree.EvalC (gnpSignalRequest false)
      (gnpSignalDataCode p (gnpSignalPeerResult (gnpSignalPeerSeed false) true)) Tree.tt k) := by
  constructor
  · intro h
    have he := (gnpSignal_request_iff _ m true).1 h
    change false = true at he
    cases he
  · intro h
    have he := (gnpSignal_request_iff _ p false).1 h
    change true = false at he
    cases he

/-- At any one of the three actual ingress cuts, the other fixed context
and this receiver's own request may be public parameters. The independent
incoming request remains the sole varying local input. A raw triple-state
controller or an early task query would not satisfy this boundary. -/
theorem gnpSignal_cycle_local_necessity (parameters : Tree) (own other : Bool) (policy : Tree) :
    ∃ remote, ¬ gnpSignalPolicySuccess policy (.fork parameters (.fork (gtBool own) (gtBool other)))
      (gnpSignalPeerCode 1 (gnpSignalPeerSeed own)) (fun _ => .leaf) remote :=
  gnpSignal_erasure_fails_somewhere policy (.fork parameters (.fork (gtBool own) (gtBool other)))
    (gnpSignalPeerCode 1 (gnpSignalPeerSeed own)) (fun _ => .leaf) rfl

end Gat
end TreeCalculus

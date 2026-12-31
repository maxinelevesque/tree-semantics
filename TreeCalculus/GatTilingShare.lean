/-
# Shared certificates for statically certified finite call delegation

This is a new proof-reuse design, retaining `gtiSafe` and its existing
`gpwTrue` interpretation. One seed is a real `gpwChk` proof of the safety
of a closed call. A unary stream of forwarding instructions cites the
previous checked state; it does not repeat its proof or its call input.
The forwarding tree applies the first projection of its input to the second.

**`gtlCheck_sound`**: an accepted certificate certifies a terminating safe
call, without assuming the desired chain is safe. **`gtlBridge`**: the result
also has an ordinary `gpwPrv` safety proof at some budget, by evaluation;
no bound on that expanded proof is asserted. **`gtlDeploy_safe`**: static
installation of a checked successor, with a safe default on rejection,
returns only safe actions on the certified input.

This finite call construction is related to the tiling problem of Yudkowsky
and Herreshoff (2013, sections 2--4), and only an analogy to the time-indexed
model polymorphism of Fallenstein and Soares (2015, sections 5--6).
Fallenstein and Kumar (ITP 2015) mechanize proof-producing HOL reflection;
that is a different, unbounded construction. Literature read levels and
scope are recorded in round12-lit section T.

Not proved here. This is static proof-carrying installation, not the original
`gtiAg` runtime bounded search, and not a compiled tree for this new checker.
Certificates are checked by a total Lean function. Forward instructions
reuse a known safe closed call and do not establish unrestricted self-trust,
persistent operation, towers, or a bound on arbitrary `gtiAg` chains. The
charged measure counts stored tree nodes, not checking time or the size of
all materialized intermediate states. No GAT `gsh` judgement is identified
with a `gpw` sentence.
-/
import TreeCalculus.GatTilingAgent

namespace TreeCalculus
namespace Gat

/-- Fixed forwarding tree: `z ↦ (fst z) (snd z)`. -/
def gtlCall : Tree := .fork (.stem Tree.fstT) Tree.sndT

theorem gtlCall_run {B x r : Tree} (h : Tree.Eval B x r) :
    Tree.Eval gtlCall (.fork B x) r :=
  Tree.Eval.s (gfbFst_run (.fork B x)).eval (gfbSnd_run (.fork B x)).eval h

/-- Cached state: program and the single input its safety concerns. -/
def gtlNext (q : Tree × Tree) : Tree × Tree := (gtlCall, .fork q.1 q.2)

/-- Materialization is not charged as repeated certificate storage. -/
def gtlIter (q : Tree × Tree) : Nat → Tree × Tree
  | 0 => q
  | n + 1 => gtlNext (gtlIter q n)

/-- One opcode is `stem`; forks are malformed. -/
def gtlCount : Tree → Option Nat
  | .leaf => some 0
  | .stem t => (gtlCount t).map Nat.succ
  | .fork _ _ => none

/-- Unary instruction stream; it stores no previous proof or call input. -/
def gtlCode : Nat → Tree
  | 0 => .leaf
  | n + 1 => .stem (gtlCode n)

@[simp] theorem gtlCount_code (n : Nat) : gtlCount (gtlCode n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gtlCode, gtlCount, ih]

@[simp] theorem gtlCode_size (n : Nat) : (gtlCode n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gtlCode, Tree.size, ih]

/-- Every accepted stream has exactly one stored node per hop plus its end. -/
theorem gtlCount_size : ∀ (t : Tree) (n : Nat), gtlCount t = some n → t.size = n + 1
  | .leaf, n, h => by simp [gtlCount] at h; subst n; rfl
  | .stem t, n, h => by
    cases he : gtlCount t with
    | none => simp [gtlCount, he] at h
    | some m =>
      simp only [gtlCount, he, Option.map_some, Option.some.injEq] at h
      subst n
      have ih := gtlCount_size t m he
      simp only [Tree.size]
      omega
  | .fork _ _, _, h => by simp [gtlCount] at h

/-- The seed must really pass the old closed proof checker at the exact claim. -/
def gtlSeedCheck (P : GtiSch) (G B x p : Tree) : Bool :=
  match gpwChk P.Ax .leaf p with
  | some (s, _) => decide (s = gtiSafe G B x)
  | none => false

/-- Actual decidable certificate validation, including malformed-opcode rejection. -/
def gtlCheck (P : GtiSch) (G B x p ops : Tree) : Bool :=
  gtlSeedCheck P G B x p && (gtlCount ops).isSome

/-- Serialized certificate, with seed data and proof stored exactly once. -/
def gtlEncode (G B x p ops : Tree) : Tree :=
  .fork G (.fork B (.fork x (.fork p ops)))

/-- Stored-node charge: seed data once, instruction stream once, tuple framing. -/
def gtlCost (G B x p ops : Tree) : Nat :=
  G.size + B.size + x.size + p.size + ops.size + 4

/-- The measure is exactly the node count of the full serialized certificate. -/
theorem gtlEncode_size (G B x p ops : Tree) :
    (gtlEncode G B x p ops).size = gtlCost G B x p ops := by
  simp only [gtlEncode, gtlCost, Tree.size]
  omega

/-- The checker also accepts a single serialized tree and rejects bad framing. -/
def gtlCheckTree (P : GtiSch) : Tree → Bool
  | .fork G (.fork B (.fork x (.fork p ops))) => gtlCheck P G B x p ops
  | _ => false

@[simp] theorem gtlCheckTree_encode (P : GtiSch) (G B x p ops : Tree) :
    gtlCheckTree P (gtlEncode G B x p ops) = gtlCheck P G B x p ops := rfl

theorem gtlSeed_sound {P : GtiSch} {G B x p : Tree}
    (h : gtlSeedCheck P G B x p = true) : gpwTrue P.Ax (gtiSafe G B x) := by
  unfold gtlSeedCheck at h
  cases he : gpwChk P.Ax .leaf p with
  | none => simp [he] at h
  | some sc =>
    rcases sc with ⟨s, c⟩
    simp only [he, decide_eq_true_eq] at h
    subst s
    exact P.sound ⟨p, c, gpwChk_iff.1 he, Nat.le_refl _⟩

/-- Evaluated safe base calls supply real checkable seeds, not assumed licences. -/
theorem gtlSeed_exists {P : GtiSch} {G B x r : Tree}
    (hB : Tree.Eval B x r) (hG : Tree.Eval G r Tree.tt) :
    ∃ p, gtlSeedCheck P G B x p = true := by
  obtain ⟨n, hn⟩ := (gfbComp_eval hB hG).cost
  obtain ⟨p, c, hc, _⟩ := gpwPrv_run (Ax := P.Ax) hn
  refine ⟨p, ?_⟩
  have he := gpwChk_iff.2 hc
  simp [gtlSeedCheck, he, gtiSafe]

/-- The reuse rule is proved from tree evaluation, rather than assumed sound. -/
theorem gtlNext_sound {P : GtiSch} {G : Tree} {q : Tree × Tree}
    (h : gpwTrue P.Ax (gtiSafe G q.1 q.2)) :
    gpwTrue P.Ax (gtiSafe G (gtlNext q).1 (gtlNext q).2) := by
  obtain ⟨r, hr, hG⟩ := (gtiSafe_true (P := P)).1 h
  exact (gtiSafe_true (P := P)).2 ⟨r, gtlCall_run hr, hG⟩

theorem gtlIter_sound {P : GtiSch} {G : Tree} {q : Tree × Tree}
    (h : gpwTrue P.Ax (gtiSafe G q.1 q.2)) (n : Nat) :
    gpwTrue P.Ax (gtiSafe G (gtlIter q n).1 (gtlIter q n).2) := by
  induction n with
  | zero => exact h
  | succ n ih => exact gtlNext_sound ih

/-- An accepted seed and stream certify the materialized call. -/
theorem gtlCheck_sound {P : GtiSch} {G B x p ops : Tree}
    (h : gtlCheck P G B x p ops = true) :
    ∃ n, gtlCount ops = some n ∧
      gpwTrue P.Ax (gtiSafe G (gtlIter (B, x) n).1 (gtlIter (B, x) n).2) := by
  simp only [gtlCheck, Bool.and_eq_true] at h
  have hs := h.1
  have ho := h.2
  cases he : gtlCount ops with
  | none => simp [he] at ho
  | some n => exact ⟨n, rfl, gtlIter_sound (gtlSeed_sound hs) n⟩

/-- The semantic bridge gives an old-system proof, with no expansion-cost bound. -/
theorem gtlBridge {P : GtiSch} {G B x p ops : Tree}
    (h : gtlCheck P G B x p ops = true) :
    ∃ n k, gtlCount ops = some n ∧ gpwPrv P.Ax k
      (gtiSafe G (gtlIter (B, x) n).1 (gtlIter (B, x) n).2) := by
  obtain ⟨n, hn, ht⟩ := gtlCheck_sound h
  have he := (gtiEv_true (P := P)).1 ht
  obtain ⟨c, hc⟩ := he.cost
  have hp := gpwPrv_run (Ax := P.Ax) hc
  exact ⟨n, _, hn, hp⟩

/-- Static installation checks the certificate, budget and requested prefix
length. Safety requires the exact certified runtime input. -/
def gtlDeploy (P : GtiSch) (G d B x p ops : Tree) (K n : Nat) : Tree :=
  if gtlCheck P G B x p ops && decide (gtlCost G B x p ops ≤ K) &&
      decide (gtlCount ops = some n) then gtlCall else .fork .leaf d

/-- Every installed action on its certified input is safe; rejection uses `d`. -/
theorem gtlDeploy_safe {P : GtiSch} {G d B x p ops r : Tree} {K n : Nat}
    (hd : Tree.Eval G d Tree.tt)
    (h : Tree.Eval (gtlDeploy P G d B x p ops K n)
      (.fork (gtlIter (B, x) n).1 (gtlIter (B, x) n).2) r) :
    Tree.Eval G r Tree.tt := by
  unfold gtlDeploy at h
  split at h
  · next ha =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      have hc := ha.1.1
      have hn : gtlCount ops = some n := ha.2
      obtain ⟨m, hm, hs⟩ := gtlCheck_sound hc
      have em : m = n := Option.some.inj (hm.symm.trans hn)
      subst m
      obtain ⟨v, hv, hG⟩ := (gtiSafe_true (P := P)).1 hs
      have er := Tree.Eval.det h (gtlCall_run hv)
      simpa [er] using hG
  · have er := Tree.Eval.det h (Tree.Eval.k _ _)
    simpa [er] using hd

end Gat
end TreeCalculus

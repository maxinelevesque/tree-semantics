/-
# Every tree pair accepted by the verifier is a canonical encoding

The verifier's mirror is total on all trees (frozen `GatAffinePushVerify`).
Here acceptance is decoded, not assumed: from `r15APChkRawT inst raw = tt` we
reconstruct `n`, an edge list of endpoint/offset triples (hence a graph `G`
with `m` edges and offsets `b`), and a raw answer `r`, with
`inst = r15APInstance G b`, `raw = r15APRawCode r` and the native checker
accepting `r`. Numerals, endpoint bounds, canonical bits, the table's exact
length and Boolean entries, each step's edge index and direction, and the
walk's start vertex are all recovered from what the mirror actually tested.
Composed with EvalC determinism, a `tt` from the actual verifier tree on ANY
input pair yields a canonical instance and a natively sound answer.

Not proved here: uniqueness of the decoded graph beyond equality of encodings
(encodings are injective on graphs only up to this construction) and any
cost statement; rejection costs are already bounded in the verifier module.
-/
import TreeCalculus.GatAffinePushSolver

namespace TreeCalculus
namespace Gat

/-! ## Decoding the primitive tests -/

theorem r15APDec_num : ∀ t : Tree, r15APIsNumT t = true → ∃ k, t = Tree.num k
  | .leaf, _ => ⟨0, rfl⟩
  | .stem u, h => by
    obtain ⟨k, hk⟩ := r15APDec_num u h
    exact ⟨k + 1, congrArg Tree.stem hk⟩
  | .fork _ _, h => by cases h

theorem r15APDec_lt : ∀ (n : Nat) (a : Tree), r15APLtT a (Tree.num n) = true →
    ∃ s, s < n ∧ a = Tree.num s
  | 0, a, h => by cases a <;> cases h
  | _ + 1, .leaf, _ => ⟨0, by omega, rfl⟩
  | n + 1, .stem a', h => by
    obtain ⟨s, hs, he⟩ := r15APDec_lt n a' h
    exact ⟨s + 1, by omega, congrArg Tree.stem he⟩
  | _ + 1, .fork _ _, h => by cases h

theorem r15APDec_bool : ∀ t : Tree, r15APBoolOkT t = true → ∃ bit, t = gtBool bit
  | .leaf, _ => ⟨false, rfl⟩
  | .stem .leaf, _ => ⟨true, rfl⟩
  | .stem (.stem _), h => by cases h
  | .stem (.fork _ _), h => by cases h
  | .fork _ _, h => by cases h

theorem r15APDec_instEdge (n : Nat) : ∀ edge : Tree, r15APInstEdgeT (Tree.num n) edge = true →
    ∃ t : Fin n × Fin n × Bool, edge = r15APTripleCode t
  | .leaf, h => by cases h
  | .stem _, h => by cases h
  | .fork _ .leaf, h => by cases h
  | .fork _ (.stem _), h => by cases h
  | .fork sT (.fork dT bitT), h => by
    simp only [r15APInstEdgeT, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s, hs, rfl⟩ := r15APDec_lt n sT h1
    obtain ⟨d, hd, rfl⟩ := r15APDec_lt n dT h2
    obtain ⟨bit, rfl⟩ := r15APDec_bool bitT h3
    exact ⟨(⟨s, hs⟩, ⟨d, hd⟩, bit), rfl⟩

theorem r15APDec_instEdges (n : Nat) : ∀ E : Tree, r15APInstEdgesT (Tree.num n) E = true →
    ∃ l : List (Fin n × Fin n × Bool), E = r15APList (l.map r15APTripleCode)
  | .leaf, _ => ⟨[], rfl⟩
  | .stem _, h => by cases h
  | .fork edge rest, h => by
    simp only [r15APInstEdgesT, Bool.and_eq_true] at h
    obtain ⟨l, hl⟩ := r15APDec_instEdges n rest h.2
    obtain ⟨t, ht⟩ := r15APDec_instEdge n edge h.1
    exact ⟨t :: l, by rw [ht, hl]; rfl⟩

theorem r15APDec_len : ∀ (L : Tree) (k : Nat), r15APLenOkT L (Tree.num k) = true →
    ∃ l : List Bool, l.length = k ∧ L = r15APList (l.map gtBool)
  | .leaf, 0, _ => ⟨[], rfl, rfl⟩
  | .leaf, _ + 1, h => by cases h
  | .stem _, _, h => by cases h
  | .fork _ _, 0, h => by cases h
  | .fork hd tl, k + 1, h => by
    have hb : ∃ bit, hd = gtBool bit ∧ r15APLenOkT tl (Tree.num k) = true := by
      cases hd with
      | leaf => exact ⟨false, rfl, h⟩
      | stem u =>
        cases u with
        | leaf => exact ⟨true, rfl, h⟩
        | stem _ => cases h
        | fork _ _ => cases h
      | fork _ _ => cases h
    obtain ⟨bit, hbit, ht⟩ := hb
    obtain ⟨l, hl, htl⟩ := r15APDec_len tl k ht
    exact ⟨bit :: l, by simp [hl], by rw [hbit, htl]; rfl⟩

theorem r15APDec_nth : ∀ (i : Tree) (xs : List Tree) (x : Tree),
    r15APNthT (r15APList xs) i = .stem x → ∃ k, ∃ h : k < xs.length, i = Tree.num k ∧ xs[k] = x := by
  intro i
  induction i with
  | leaf =>
    intro xs x h
    cases xs with
    | nil => cases h
    | cons y ys =>
      cases h
      exact ⟨0, by simp, rfl, rfl⟩
  | stem i ih =>
    intro xs x h
    cases xs with
    | nil => cases h
    | cons y ys =>
      obtain ⟨k, hk, hi, hx⟩ := ih ys x h
      exact ⟨k + 1, by simp; omega, congrArg Tree.stem hi, by simpa using hx⟩
  | fork _ _ _ _ =>
    intro xs x h
    cases xs <;> cases h

/-! ## The decoded instance -/

def r15APDecGraph (n : Nat) (l : List (Fin n × Fin n × Bool)) : r15AffineGraph n l.length where
  src := fun e => l[e].1
  dst := fun e => l[e].2.1

def r15APDecOffset {n : Nat} (l : List (Fin n × Fin n × Bool)) : r15AffineOffset l.length :=
  fun e => l[e].2.2

theorem r15APDec_instance (n : Nat) (l : List (Fin n × Fin n × Bool)) :
    r15APInstance (r15APDecGraph n l) (r15APDecOffset l) =
      .fork (Tree.num n) (r15APList (l.map r15APTripleCode)) := by
  unfold r15APInstance
  congr 2
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.length
  · simp [r15APEdgeList, r15APDecGraph, r15APDecOffset, r15APTripleCode, hi]
  · simp [r15APEdgeList, hi]

/-- An edge of a serialized instance found by lookup is the code of an actual edge. -/
theorem r15APDec_edge {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (eT edge : Tree)
    (h : r15APNthT (r15APList (r15APEdgeList G b)) eT = .stem edge) :
    ∃ e : Fin m, eT = Tree.num e.val ∧ edge = r15APEdgeCode (G.src e).val (G.dst e).val (b e) := by
  obtain ⟨k, hk, hi, hx⟩ := r15APDec_nth eT _ edge h
  have hkm : k < m := by simpa [r15APEdgeList] using hk
  refine ⟨⟨k, hkm⟩, hi, ?_⟩
  rw [← hx]
  simp [r15APEdgeList]

/-! ## Decoding accepted walks -/

theorem r15APDec_walk {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (S : Tree) :
    ∀ (stepsT : Tree) (c : Fin n) (par : Bool),
      r15APWalkT (r15APList (r15APEdgeList G b)) S (Tree.num c.val) (gtBool par) stepsT =
        .stem .leaf → ∃ steps : List (r15AffineForestStep m), stepsT = r15APStepsCode steps := by
  intro stepsT
  induction stepsT with
  | leaf => intro c par _; exact ⟨[], rfl⟩
  | stem u _ => intro c par h; cases h
  | fork step rest _ ih =>
    intro c par h
    cases step with
    | leaf => cases h
    | stem _ => cases h
    | fork eT dirT =>
      cases hn : r15APNthT (r15APList (r15APEdgeList G b)) eT with
      | leaf => simp [r15APWalkT, hn] at h
      | fork _ _ => simp [r15APWalkT, hn] at h
      | stem edge =>
        obtain ⟨e, he, hedge⟩ := r15APDec_edge G b eT edge hn
        subst hedge
        subst he
        cases dirT with
        | leaf =>
          by_cases hc : Tree.num (G.dst e).val = Tree.num c.val
          · have hrec : r15APWalkT (r15APList (r15APEdgeList G b)) S (Tree.num (G.src e).val)
                (gtBool (r15AffineXor (b e) par)) rest = .stem .leaf := by
              simpa [r15APWalkT, hn, r15APEdgeCode, hc, r15APXorT_gtBool] using h
            obtain ⟨steps, hs⟩ := ih (G.src e) (r15AffineXor (b e) par) hrec
            exact ⟨(e, false) :: steps, by rw [hs]; rfl⟩
          · simp [r15APWalkT, hn, r15APEdgeCode, hc] at h
        | stem w =>
          cases w with
          | leaf =>
            by_cases hc : Tree.num (G.src e).val = Tree.num c.val
            · have hrec : r15APWalkT (r15APList (r15APEdgeList G b)) S (Tree.num (G.dst e).val)
                  (gtBool (r15AffineXor (b e) par)) rest = .stem .leaf := by
                simpa [r15APWalkT, hn, r15APEdgeCode, hc, r15APXorT_gtBool] using h
              obtain ⟨steps, hs⟩ := ih (G.dst e) (r15AffineXor (b e) par) hrec
              exact ⟨(e, true) :: steps, by rw [hs]; rfl⟩
            · simp [r15APWalkT, hn, r15APEdgeCode, hc] at h
          | stem _ => simp [r15APWalkT, hn, r15APEdgeCode] at h
          | fork _ _ => simp [r15APWalkT, hn, r15APEdgeCode] at h
        | fork _ _ => simp [r15APWalkT, hn, r15APEdgeCode] at h

/-- An accepted walk starts at an actual vertex: the first step's endpoint. -/
theorem r15APDec_start {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (startT stepsT : Tree)
    (h : r15APWalkT (r15APList (r15APEdgeList G b)) startT startT .leaf stepsT = .stem .leaf) :
    ∃ s : Fin n, startT = Tree.num s.val := by
  cases stepsT with
  | leaf => simp [r15APWalkT] at h
  | stem _ => cases h
  | fork step rest =>
    cases step with
    | leaf => cases h
    | stem _ => cases h
    | fork eT dirT =>
      cases hn : r15APNthT (r15APList (r15APEdgeList G b)) eT with
      | leaf => simp [r15APWalkT, hn] at h
      | fork _ _ => simp [r15APWalkT, hn] at h
      | stem edge =>
        obtain ⟨e, _, hedge⟩ := r15APDec_edge G b eT edge hn
        subst hedge
        cases dirT with
        | leaf =>
          by_cases hc : Tree.num (G.dst e).val = startT
          · exact ⟨G.dst e, hc.symm⟩
          · simp [r15APWalkT, hn, r15APEdgeCode, hc] at h
        | stem w =>
          cases w with
          | leaf =>
            by_cases hc : Tree.num (G.src e).val = startT
            · exact ⟨G.src e, hc.symm⟩
            · simp [r15APWalkT, hn, r15APEdgeCode, hc] at h
          | stem _ => simp [r15APWalkT, hn, r15APEdgeCode] at h
          | fork _ _ => simp [r15APWalkT, hn, r15APEdgeCode] at h
        | fork _ _ => simp [r15APWalkT, hn, r15APEdgeCode] at h

/-! ## Canonical decoding of every accepted pair -/

theorem r15APDec_check {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (r : r15AffinePushRaw n m) (h : r15APChkRawT (r15APInstance G b) (r15APRawCode r) = .stem .leaf) :
    r15AffinePushCheckRaw G b r = true := by
  rw [r15APChkRawT_code] at h
  cases hc : r15AffinePushCheckRaw G b r with
  | true => rfl
  | false =>
    rw [hc] at h
    cases h

/-- Acceptance by the verifier's mirror decodes to a canonical instance and a
raw answer that the native checker accepts. -/
theorem r15APDecode_accept (inst raw : Tree) (h : r15APChkRawT inst raw = .stem .leaf) :
    ∃ (n m : Nat) (G : r15AffineGraph n m) (b : r15AffineOffset m) (r : r15AffinePushRaw n m),
      inst = r15APInstance G b ∧ raw = r15APRawCode r ∧ r15AffinePushCheckRaw G b r = true := by
  unfold r15APChkRawT at h
  by_cases hi : r15APInstOkT inst = true
  · rw [ite_eq_left hi] at h
    cases inst with
    | leaf => cases hi
    | stem _ => cases hi
    | fork nT E =>
      simp only [r15APInstOkT, Bool.and_eq_true] at hi
      obtain ⟨n, hn⟩ := r15APDec_num nT hi.1
      subst hn
      obtain ⟨l, hl⟩ := r15APDec_instEdges n E hi.2
      subst hl
      have hI := r15APDec_instance n l
      refine ⟨n, l.length, r15APDecGraph n l, r15APDecOffset l, ?_⟩
      rw [← hI] at h
      cases raw with
      | leaf => cases h
      | stem _ => cases h
      | fork tag payload =>
        cases tag with
        | fork _ _ => cases h
        | leaf =>
          dsimp only at h
          have ht : r15APChkTableT (r15APInstance (r15APDecGraph n l) (r15APDecOffset l))
              payload = true := by
            cases hc : r15APChkTableT (r15APInstance (r15APDecGraph n l) (r15APDecOffset l)) payload
            · rw [hc] at h
              cases h
            · rfl
          have hlen : r15APLenOkT payload (Tree.num n) = true := by
            have h2 := ht
            simp only [r15APChkTableT, r15APInstance, Bool.and_eq_true] at h2
            exact h2.1
          obtain ⟨bs, _, hbs⟩ := r15APDec_len payload n hlen
          subst hbs
          refine ⟨.table ⟨bs⟩, hI.symm, rfl, ?_⟩
          exact (r15APChkTableT_code (r15APDecGraph n l) (r15APDecOffset l) ⟨bs⟩).symm.trans ht
        | stem w =>
          cases w with
          | stem _ => cases h
          | fork _ _ => cases h
          | leaf =>
            dsimp only at h
            cases payload with
            | leaf => cases h
            | stem _ => cases h
            | fork startT stepsT =>
              have hw : r15APWalkT (r15APList (r15APEdgeList (r15APDecGraph n l) (r15APDecOffset l)))
                  startT startT .leaf stepsT = .stem .leaf := h
              obtain ⟨s, hs⟩ := r15APDec_start _ _ startT stepsT hw
              subst hs
              obtain ⟨steps, hst⟩ := r15APDec_walk _ _ (Tree.num s.val) stepsT s false hw
              subst hst
              refine ⟨.oddWalk s steps, hI.symm, rfl, ?_⟩
              apply r15APDec_check
              unfold r15APChkRawT
              rw [ite_eq_left (r15APInstOkT_instance _ _)]
              exact hw
  · rw [ite_eq_right hi] at h
    cases h

/-- A `tt` from the actual verifier tree on ANY input pair certifies a
canonical instance, a canonical answer, native acceptance and its meaning. -/
theorem r15APVerifier_decode (inst raw : Tree) (steps : Nat)
    (h : Tree.EvalC r15APVerifier (.fork inst raw) Tree.tt steps) :
    ∃ (n m : Nat) (G : r15AffineGraph n m) (b : r15AffineOffset m) (r : r15AffinePushRaw n m),
      inst = r15APInstance G b ∧ raw = r15APRawCode r ∧ r15AffinePushCheckRaw G b r = true ∧
        r15AffinePushRawSound G b r := by
  obtain ⟨N, hrun, _⟩ := r15APVerifier_evalC inst raw
  have he := (Tree.EvalC.det h hrun).1
  obtain ⟨n, m, G, b, r, hi, hr, hc⟩ := r15APDecode_accept inst raw he.symm
  exact ⟨n, m, G, b, r, hi, hr, hc, r15AffinePushCheckRaw_sound G b r hc⟩

end Gat
end TreeCalculus

/-
# Total compact admission, before compilation

These functions operate on arbitrary raw trees. The proof checker is the real
`gpwChkT` mirror, not a supplied oracle. Every graph cell is checked, including
unused seeds/arms and the final list terminator. A successful route contains
the original graph bytes and root, with one extra stem for sufficient fuel.

Not proved here. Evaluation counts of the compiled validator are not bounded
by the physical wire size here; seed checking can perform bounded evaluations
with large fuel. Persistent updates and proof discovery remain separate.
-/
import TreeCalculus.GatDagPushContract

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gdpSeedB (Ax G B x p : Tree) : Bool :=
  match gpwChkT Ax .leaf p with
  | .stem (.fork s _) => decide (s = gtiSafe G B x)
  | _ => false

theorem gdpSeedB_eq (P : GtiSch) (G B x p : Tree) :
    gdpSeedB P.Ax G B x p = gtlSeedCheck P G B x p := by
  have hr := gpwChkT_rel P.Ax .leaf p
  cases hc : gpwChk P.Ax .leaf p with
  | none =>
    have he : gpwChkT P.Ax .leaf p = .leaf := by
      simpa only [hc, gpwRelO] using hr
    simp only [gdpSeedB, gtlSeedCheck, hc, he]
  | some sc =>
    obtain ⟨s, c⟩ := sc
    obtain ⟨cT, he, _⟩ := (by simpa only [hc, gpwRelO] using hr :
      ∃ cT, gpwChkT P.Ax .leaf p = .stem (.fork s cT) ∧ gpwVal cT = c)
    simp only [gdpSeedB, gtlSeedCheck, hc, he]

/-- Canonical unary reference, strictly below the generated prefix counter. -/
def gdpLess : Tree → Tree → Bool
  | .leaf, .stem _ => true
  | .stem i, .stem k => gdpLess i k
  | _, _ => false

theorem gdpLess_read (t : Tree) (k : Nat) :
    gdpLess t (r15DagIndex k) =
      match r15DagReadIndex t with
      | none => false
      | some i => decide (i < k) := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf => rfl
    | fork a b => rfl
    | stem t =>
      cases h : r15DagReadIndex t <;> simp [gdpLess, r15DagIndex, r15DagReadIndex, h]
  | succ k ih =>
    cases t with
    | leaf => simp [gdpLess, r15DagIndex, r15DagReadIndex]
    | fork a b => rfl
    | stem t =>
      rw [r15DagIndex, gdpLess, ih]
      cases h : r15DagReadIndex t <;> simp [r15DagReadIndex, h]

def gdpBoolB : Tree → Bool
  | .leaf => true
  | .stem .leaf => true
  | _ => false

theorem gdpBoolB_read (t : Tree) :
    gdpBoolB t = (r15DagReadBool t).isSome := by
  cases t with
  | leaf => rfl
  | fork a b => rfl
  | stem t => cases t <;> rfl

def gdpNodeB (Ax G k : Tree) : Tree → Bool
  | .fork .leaf (.fork B (.fork x p)) => gdpSeedB Ax G B x p
  | .fork (.stem .leaf) i => gdpLess i k
  | .fork (.stem (.stem .leaf)) (.fork i (.fork j b)) =>
      gdpLess i k && (gdpLess j k && gdpBoolB b)
  | _ => false

theorem gdpNodeB_read (P : GtiSch) (G t : Tree) (k : Nat) :
    gdpNodeB P.Ax G (r15DagIndex k) t =
      match r15DagReadCallNode t with
      | none => false
      | some n => r15DagGraphNodeCheck P G k n := by
  rcases t with _ | _ | ⟨tag, payload⟩
  · rfl
  · rfl
  · rcases tag with _ | tag | ⟨a, b⟩
    · rcases payload with _ | _ | ⟨B, payload⟩
      · rfl
      · rfl
      · rcases payload with _ | _ | ⟨x, p⟩
        · rfl
        · rfl
        · exact gdpSeedB_eq P G B x p
    · rcases tag with _ | tag | ⟨a, b⟩
      · rw [gdpNodeB, r15DagReadCallNode, gdpLess_read]
        cases r15DagReadIndex payload <;> rfl
      · rcases tag with _ | tag | ⟨a, b⟩
        · rcases payload with _ | _ | ⟨i, payload⟩
          · rfl
          · rfl
          · rcases payload with _ | _ | ⟨j, b⟩
            · rfl
            · rfl
            · rw [gdpNodeB, gdpLess_read, gdpLess_read, gdpBoolB_read]
              cases hi : r15DagReadIndex i <;>
                cases hj : r15DagReadIndex j <;> cases hb : r15DagReadBool b <;>
                simp [r15DagReadCallNode, hi, hj, hb, r15DagGraphNodeCheck]
        · rfl
        · rfl
      · rfl
    · rfl

def gdpListB (Ax G : Tree) : Tree → Tree → Bool
  | _, .leaf => true
  | _, .stem _ => false
  | k, .fork n ns => gdpNodeB Ax G k n && gdpListB Ax G (.stem k) ns

theorem gdpListB_read (P : GtiSch) (G t : Tree) (k : Nat) :
    gdpListB P.Ax G (r15DagIndex k) t =
      match r15DagReadCallList t with
      | none => false
      | some ns => r15DagGraphValidateFrom P G k ns := by
  induction t generalizing k with
  | leaf => rfl
  | stem t ih => rfl
  | fork n ns ihn ihns =>
    change (gdpNodeB P.Ax G (r15DagIndex k) n &&
      gdpListB P.Ax G (r15DagIndex (k + 1)) ns) = _
    rw [gdpNodeB_read, ihns]
    cases hn : r15DagReadCallNode n <;> cases hs : r15DagReadCallList ns <;>
      simp [r15DagReadCallList, hn, hs, r15DagGraphValidateFrom]

/-- Strict lookup rejects a noncanonical reference instead of normalizing it. -/
def gdpNth : Tree → Tree → Option Tree
  | .fork n _, .leaf => some n
  | .fork _ ns, .stem i => gdpNth ns i
  | _, _ => none

theorem gdpNth_code (ns : List r15DagCallNode) (i : Tree) :
    gdpNth (r15DagCallCodeList ns) i =
      (r15DagReadIndex i).bind (fun j => (r15DagLookup ns j).map r15DagCallNodeCode) := by
  induction ns generalizing i with
  | nil =>
    cases i with
    | leaf => rfl
    | fork a b => rfl
    | stem i =>
      cases h : r15DagReadIndex i <;>
        simp [r15DagCallCodeList, gdpNth, r15DagReadIndex, h, r15DagLookup]
  | cons n ns ih =>
    cases i with
    | leaf => rfl
    | fork a b => rfl
    | stem i =>
      rw [r15DagCallCodeList, gdpNth, ih]
      cases h : r15DagReadIndex i <;> simp [r15DagReadIndex, h, r15DagLookup]

def gdpInputB (node x : Tree) : Bool :=
  match node with
  | .fork .leaf (.fork _ (.fork y _)) => decide (y = x)
  | .fork (.stem .leaf) i => decide (i = x)
  | .fork (.stem (.stem .leaf)) (.fork _ (.fork _ b)) => decide (b = x)
  | _ => false

theorem gdpInputB_code (node : r15DagCallNode) (x : Tree) :
    gdpInputB (r15DagCallNodeCode node) x = decide (r15DagGraphInput node = x) := by
  cases node <;> rfl

def gdpRootB (code root x : Tree) : Bool :=
  match gdpNth code root with
  | none => false
  | some n => gdpInputB n x

theorem gdpRootB_code (ns : List r15DagCallNode) (i : Nat) (x : Tree) :
    gdpRootB (r15DagCallCodeList ns) (r15DagIndex i) x =
      match r15DagLookup ns i with
      | none => false
      | some n => decide (r15DagGraphInput n = x) := by
  rw [gdpRootB, gdpNth_code, r15DagIndex_read]
  cases h : r15DagLookup ns i <;> simp [h, gdpInputB_code]

/-- An exact guard, exact root identity, whole graph validation and exact input. -/
def gdpCheckB (Ax G : Tree) : Tree → Bool
  | .fork (.fork H (.fork certified code)) (.fork requested x) =>
      decide (H = G) && (decide (certified = requested) &&
        (gdpListB Ax G .leaf code && gdpRootB code certified x))
  | _ => false

/-- A successful route uses precisely the checked graph bytes/root. -/
def gdpRoute (Ax G : Tree) : Tree → Tree
  | .fork (.fork H (.fork root code)) (.fork requested x) =>
      if gdpCheckB Ax G (.fork (.fork H (.fork root code)) (.fork requested x))
      then .stem (.fork (.stem root) (.fork code root)) else .leaf
  | _ => .leaf

theorem gdpReadIndex_canonical : ∀ (t : Tree) (i : Nat),
    r15DagReadIndex t = some i → t = r15DagIndex i
  | .leaf, i, h => by simp only [r15DagReadIndex, Option.some.injEq] at h; subst i; rfl
  | .fork a b, i, h => by simp [r15DagReadIndex] at h
  | .stem t, i, h => by
    cases hd : r15DagReadIndex t with
    | none => simp [r15DagReadIndex, hd] at h
    | some j =>
      simp only [r15DagReadIndex, hd, Option.map_some, Option.some.injEq] at h
      subst i
      rw [gdpReadIndex_canonical t j hd]
      rfl

theorem gdpReadBool_canonical (t : Tree) (b : Bool)
    (h : r15DagReadBool t = some b) : t = gtBool b := by
  rcases t with _ | t | ⟨a, c⟩
  · simp only [r15DagReadBool, Option.some.injEq] at h; subst b; rfl
  · cases t <;> simp_all [r15DagReadBool, gtBool]
  · simp [r15DagReadBool] at h

theorem gdpReadNode_canonical (t : Tree) (node : r15DagCallNode)
    (h : r15DagReadCallNode t = some node) : t = r15DagCallNodeCode node := by
  rcases t with _ | _ | ⟨tag, payload⟩
  · simp [r15DagReadCallNode] at h
  · simp [r15DagReadCallNode] at h
  · rcases tag with _ | tag | ⟨a, b⟩
    · rcases payload with _ | _ | ⟨B, payload⟩
      · simp [r15DagReadCallNode] at h
      · simp [r15DagReadCallNode] at h
      · rcases payload with _ | _ | ⟨x, p⟩
        · simp [r15DagReadCallNode] at h
        · simp [r15DagReadCallNode] at h
        · simp only [r15DagReadCallNode, Option.some.injEq] at h; subst node; rfl
    · rcases tag with _ | tag | ⟨a, b⟩
      · cases hi : r15DagReadIndex payload with
        | none => simp [r15DagReadCallNode, hi] at h
        | some i =>
          simp only [r15DagReadCallNode, hi, Option.map_some, Option.some.injEq] at h
          subst node
          simp only [r15DagCallNodeCode, gdpReadIndex_canonical payload i hi]
      · rcases tag with _ | tag | ⟨a, b⟩
        · rcases payload with _ | _ | ⟨i, payload⟩
          · simp [r15DagReadCallNode] at h
          · simp [r15DagReadCallNode] at h
          · rcases payload with _ | _ | ⟨j, b⟩
            · simp [r15DagReadCallNode] at h
            · simp [r15DagReadCallNode] at h
            · cases hi : r15DagReadIndex i <;> cases hj : r15DagReadIndex j <;>
                cases hb : r15DagReadBool b <;>
                simp [r15DagReadCallNode, hi, hj, hb] at h
              subst node
              simp only [r15DagCallNodeCode, gdpReadIndex_canonical _ _ hi,
                gdpReadIndex_canonical _ _ hj, gdpReadBool_canonical _ _ hb]
        · simp [r15DagReadCallNode] at h
        · simp [r15DagReadCallNode] at h
      · simp [r15DagReadCallNode] at h
    · simp [r15DagReadCallNode] at h

theorem gdpReadList_canonical : ∀ (t : Tree) (ns : List r15DagCallNode),
    r15DagReadCallList t = some ns → t = r15DagCallCodeList ns
  | .leaf, ns, h => by simp only [r15DagReadCallList, Option.some.injEq] at h; subst ns; rfl
  | .stem t, ns, h => by simp [r15DagReadCallList] at h
  | .fork n rest, ns, h => by
    cases hn : r15DagReadCallNode n <;> cases hr : r15DagReadCallList rest <;>
      simp [r15DagReadCallList, hn, hr] at h
    subst ns
    rw [gdpReadNode_canonical _ _ hn, gdpReadList_canonical _ _ hr]
    rfl

theorem gdpRootB_iff (ns : List r15DagCallNode) (root x : Tree) :
    gdpRootB (r15DagCallCodeList ns) root x = true ↔
      ∃ (i : Nat) (node : r15DagCallNode), root = r15DagIndex i ∧
        r15DagLookup ns i = some node ∧ r15DagGraphInput node = x := by
  constructor
  · intro h
    cases hi : r15DagReadIndex root with
    | none => simp [gdpRootB, gdpNth_code, hi] at h
    | some i =>
      have he := gdpReadIndex_canonical _ _ hi
      rw [he, gdpRootB_code] at h
      cases hn : r15DagLookup ns i with
      | none => simp [hn] at h
      | some node =>
        simp only [hn, decide_eq_true_eq] at h
        exact ⟨i, node, he, hn, h⟩
  · rintro ⟨i, node, rfl, hn, hx⟩
    simp only [gdpRootB_code, hn, hx, decide_true]

theorem gdpCheckB_iff (P : GtiSch) (G raw : Tree) :
    gdpCheckB P.Ax G raw = true ↔ gdpAccepted P G raw := by
  constructor
  · intro h
    rcases raw with _ | _ | ⟨cert, request⟩
    · simp [gdpCheckB] at h
    · simp [gdpCheckB] at h
    · rcases cert with _ | _ | ⟨H, cert⟩
      · simp [gdpCheckB] at h
      · simp [gdpCheckB] at h
      · rcases cert with _ | _ | ⟨root, code⟩
        · simp [gdpCheckB] at h
        · simp [gdpCheckB] at h
        · rcases request with _ | _ | ⟨requested, x⟩
          · simp [gdpCheckB] at h
          · simp [gdpCheckB] at h
          · simp only [gdpCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hguard, hroot, hlist, hinput⟩ := h
            subst H
            have hl := gdpListB_read P G code 0
            change gdpListB P.Ax G .leaf code = _ at hl
            rw [hl] at hlist
            cases hd : r15DagReadCallList code with
            | none => simp [hd] at hlist
            | some ns =>
              have hv := (r15DagGraph_validate_iff P G ns 0).1 (by simpa [hd] using hlist)
              have hc := gdpReadList_canonical _ _ hd
              rw [hc] at hinput
              obtain ⟨i, node, hi, hn, hx⟩ := (gdpRootB_iff ns root x).1 hinput
              refine ⟨⟨ns, i⟩, ⟨i, x⟩, node, ?_, hv, rfl, hn, hx⟩
              simp only [gdpWire, gdpCertificate, gdpRequestCode, hi, hc, ← hroot]
  · rintro ⟨g, q, node, rfl, hv, hroot, hn, hx⟩
    have hl := gdpListB_read P G (r15DagCallCodeList g.nodes) 0
    simp only [r15DagCallList_roundtrip] at hl
    have hlist : gdpListB P.Ax G .leaf (r15DagCallCodeList g.nodes) = true :=
      hl.trans ((r15DagGraph_validate_iff _ _ _ _).2 hv)
    simp only [gdpCheckB, gdpWire, gdpCertificate, gdpRequestCode, hroot,
      decide_true, Bool.true_and, hlist]
    rw [← hroot, gdpRootB_code, hn]
    simp only [hx, decide_true]

theorem gdpRoute_reject {Ax G raw : Tree} (h : gdpCheckB Ax G raw = false) :
    gdpRoute Ax G raw = .leaf := by
  rcases raw with _ | _ | ⟨_ | _ | ⟨H, _ | _ | ⟨root, code⟩⟩,
    _ | _ | ⟨requested, x⟩⟩ <;> simp [gdpRoute, h]

theorem gdpRoute_accept {P : GtiSch} {G : Tree} {g : gdpGraph} {q : gdpRequest}
    (h : gdpAccepted P G (gdpWire G g q)) :
    gdpRoute P.Ax G (gdpWire G g q) = .stem (gdpRouted g) := by
  have hc := (gdpCheckB_iff P G _).2 h
  change (if gdpCheckB P.Ax G (gdpWire G g q) then
    Tree.stem (.fork (.stem (r15DagIndex g.root))
      (.fork (r15DagCallCodeList g.nodes) (r15DagIndex g.root))) else .leaf) = _
  rw [ite_eq_left hc]
  rfl

end Gat
end TreeCalculus

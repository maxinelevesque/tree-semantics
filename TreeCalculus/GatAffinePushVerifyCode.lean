/-
UNCOMPILED N2 push-wave draft (roadmap C, verifier adequacy). No local
Lean/lake was run; remote elaboration awaits a parent-coordinated grant.

# The compiled verifier decides the native raw checker on canonical encodings

`r15APInstance G b` serializes an arbitrary finite affine instance and
`r15APRawCode` serializes a raw answer of roadmap A. On these encodings the
tree-level mirror of the compiled verifier equals `gtBool` of the native
`r15AffinePushCheckRaw`. Consequently the actual verifier tree, applied to the
encoded instance and the encoded raw output of the all-component solver,
returns `Tree.tt` in one EvalC execution of at most `18 + N` rules, with `N`
bounded by the explicit size expression of the verifier module.

Not proved here. Canonical decoding of every accepted *arbitrary* certificate
tree (malformed-certificate canonicity) is the next obligation; the verifier is
already proved total and exact against its mirror on all trees, and the
instance validator rejects non-numeral or out-of-range endpoints and
non-canonical bits. The solver itself is not yet an encoded tree program.
-/
import TreeCalculus.GatAffinePushVerify

namespace TreeCalculus
namespace Gat

/-! ## Serialization -/

def r15APList : List Tree → Tree
  | [] => .leaf
  | t :: ts => .fork t (r15APList ts)

def r15APOpt : Option Tree → Tree
  | none => .leaf
  | some t => .stem t

def r15APEdgeCode (s d : Nat) (bit : Bool) : Tree :=
  .fork (Tree.num s) (.fork (Tree.num d) (gtBool bit))

def r15APEdgeList {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) : List Tree :=
  List.ofFn (fun e : Fin m => r15APEdgeCode (G.src e).val (G.dst e).val (b e))

/-- The serialized instance: `fork ⌜n⌝ edges`. -/
def r15APInstance {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) : Tree :=
  .fork (Tree.num n) (r15APList (r15APEdgeList G b))

def r15APTableCode (values : Array Bool) : Tree := r15APList (values.toList.map gtBool)

def r15APStepCode {m : Nat} (s : r15AffineForestStep m) : Tree :=
  .fork (Tree.num s.1.val) (gtBool s.2)

/-- The serialized raw answer. -/
def r15APRawCode {n m : Nat} : r15AffinePushRaw n m → Tree
  | .table values => .fork .leaf (r15APTableCode values)
  | .oddWalk start steps =>
      .fork (.stem .leaf) (.fork (Tree.num start.val) (r15APList (steps.map r15APStepCode)))

/-! ## Representation lemmas -/

theorem r15APNum_inj : ∀ a b : Nat, Tree.num a = Tree.num b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    have h' : Tree.num a = Tree.num b := Tree.stem.inj h
    rw [r15APNum_inj a b h']

theorem r15APSize_num : ∀ k : Nat, r15APSize (Tree.num k) = k + 1
  | 0 => rfl
  | k + 1 => by
    show r15APSize (Tree.num k) + 1 = k + 1 + 1
    rw [r15APSize_num k]

theorem r15APNthT_list : ∀ (xs : List Tree) (i : Nat),
    r15APNthT (r15APList xs) (Tree.num i) = r15APOpt xs[i]?
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | x :: xs, i + 1 => by
    show r15APNthT (r15APList xs) (Tree.num i) = r15APOpt (x :: xs)[i + 1]?
    rw [List.getElem?_cons_succ]
    exact r15APNthT_list xs i

/-- A successful lookup in a serialized list returns one of its elements. -/
theorem r15APNthT_mem (i : Tree) : ∀ (xs : List Tree) (x : Tree),
    r15APNthT (r15APList xs) i = .stem x → x ∈ xs := by
  induction i with
  | leaf =>
    intro xs x h
    cases xs with
    | nil => cases h
    | cons y ys =>
      cases h
      exact List.mem_cons_self
  | stem i ih =>
    intro xs x h
    cases xs with
    | nil => cases h
    | cons y ys => exact List.mem_cons_of_mem _ (ih ys x h)
  | fork _ _ _ _ =>
    intro xs x h
    cases xs <;> cases h

theorem r15APLtT_num : ∀ a b : Nat, r15APLtT (Tree.num a) (Tree.num b) = decide (a < b)
  | a, 0 => by
    show r15APLtT (Tree.num a) .leaf = decide (a < 0)
    simp [r15APLtT]
  | 0, b + 1 => by
    show r15APLtT .leaf (.stem (Tree.num b)) = decide (0 < b + 1)
    simp [r15APLtT]
  | a + 1, b + 1 => by
    show r15APLtT (.stem (Tree.num a)) (.stem (Tree.num b)) = decide (a + 1 < b + 1)
    simp [r15APLtT, r15APLtT_num a b]

theorem r15APIsNumT_num : ∀ k : Nat, r15APIsNumT (Tree.num k) = true
  | 0 => rfl
  | k + 1 => r15APIsNumT_num k

theorem r15APXorT_gtBool (a c : Bool) :
    r15APXorT (gtBool a) (gtBool c) = gtBool (r15AffineXor a c) := by
  cases a <;> cases c <;> rfl

theorem r15APXor3 (a c d : Bool) :
    r15AffineXor (r15AffineXor a c) d = r15AffineXor c (r15AffineXor a d) := by
  cases a <;> cases c <;> cases d <;> rfl

theorem r15APEdgesOkT_list (table : Tree) : ∀ xs : List Tree,
    r15APEdgesOkT table (r15APList xs) = xs.all (r15APEdgeOkT table)
  | [] => rfl
  | x :: xs => by
    show (r15APEdgeOkT table x && r15APEdgesOkT table (r15APList xs)) =
      (x :: xs).all (r15APEdgeOkT table)
    exact congrArg (r15APEdgeOkT table x && ·) (r15APEdgesOkT_list table xs)

theorem r15APInstEdgesT_list (nT : Tree) : ∀ xs : List Tree,
    r15APInstEdgesT nT (r15APList xs) = xs.all (r15APInstEdgeT nT)
  | [] => rfl
  | x :: xs => by
    show (r15APInstEdgeT nT x && r15APInstEdgesT nT (r15APList xs)) =
      (x :: xs).all (r15APInstEdgeT nT)
    exact congrArg (r15APInstEdgeT nT x && ·) (r15APInstEdgesT_list nT xs)

theorem r15APNthT_edges {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (e : Fin m) : r15APNthT (r15APList (r15APEdgeList G b)) (Tree.num e.val) =
      .stem (r15APEdgeCode (G.src e).val (G.dst e).val (b e)) := by
  rw [r15APNthT_list]
  simp [r15APEdgeList, r15APOpt]

theorem r15APNthT_table (values : Array Bool) (s : Nat) (hs : s < values.size) :
    r15APNthT (r15APTableCode values) (Tree.num s) = .stem (gtBool values[s]) := by
  unfold r15APTableCode
  rw [r15APNthT_list]
  simp [r15APOpt, hs]

/-! ## The instance validator accepts every serialized instance -/

theorem r15APInstEdgeT_code (n s d : Nat) (bit : Bool) (hs : s < n) (hd : d < n) :
    r15APInstEdgeT (Tree.num n) (r15APEdgeCode s d bit) = true := by
  cases bit <;>
    simp [r15APInstEdgeT, r15APEdgeCode, r15APLtT_num, hs, hd, r15APBoolOkT, r15APIsLeaf, gtBool]

theorem r15APInstOkT_instance {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APInstOkT (r15APInstance G b) = true := by
  have hall : (r15APEdgeList G b).all (r15APInstEdgeT (Tree.num n)) = true := by
    rw [List.all_eq_true]
    intro x hx
    unfold r15APEdgeList at hx
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hx
    exact r15APInstEdgeT_code n _ _ _ (G.src e).isLt (G.dst e).isLt
  show (r15APIsNumT (Tree.num n) &&
    r15APInstEdgesT (Tree.num n) (r15APList (r15APEdgeList G b))) = true
  simp [r15APIsNumT_num, r15APInstEdgesT_list, hall]

/-- Endpoints of a serialized instance are numerals of size at most `n`. -/
theorem r15APEndpointBound_instance {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) : r15APEndpointBound (r15APInstE (r15APInstance G b)) n := by
  intro i sT dT bitT h
  have hm := r15APNthT_mem i (r15APEdgeList G b) _ h
  unfold r15APEdgeList at hm
  obtain ⟨e, he⟩ := List.mem_ofFn.1 hm
  simp only [r15APEdgeCode, Tree.fork.injEq] at he
  obtain ⟨hs, hd, _⟩ := he
  rw [← hs, ← hd, r15APSize_num, r15APSize_num]
  exact ⟨(G.src e).isLt, (G.dst e).isLt⟩

/-! ## Table answers -/

theorem r15APLenOkT_list (l : List Bool) : ∀ k : Nat,
    r15APLenOkT (r15APList (l.map gtBool)) (Tree.num k) = decide (l.length = k) := by
  induction l with
  | nil =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      first
        | rfl
        | simp [r15APList, r15APLenOkT, r15APIsLeaf, Tree.num]
  | cons x l ih =>
    intro k
    cases k with
    | zero => cases x <;> simp [r15APList, r15APLenOkT, Tree.num, gtBool]
    | succ k => cases x <;> simp [r15APList, r15APLenOkT, Tree.num, gtBool, ih]

theorem r15APEdgeOkT_code (values : Array Bool) (s d : Nat) (hs : s < values.size)
    (hd : d < values.size) (bit : Bool) :
    r15APEdgeOkT (r15APTableCode values) (r15APEdgeCode s d bit) =
      decide (r15AffineXor values[s] values[d] = bit) := by
  have h1 := r15APNthT_table values s hs
  have h2 := r15APNthT_table values d hd
  simp only [r15APEdgeOkT, r15APEdgeCode, h1, h2]
  cases values[s] <;> cases values[d] <;> cases bit <;> rfl

theorem r15APChkTableT_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (values : Array Bool) :
    r15APChkTableT (r15APInstance G b) (r15APTableCode values) =
      r15AffinePushCheckRaw G b (.table values) := by
  have hlen : r15APLenOkT (r15APTableCode values) (Tree.num n) = decide (values.size = n) := by
    unfold r15APTableCode
    rw [r15APLenOkT_list]
    simp
  show (r15APLenOkT (r15APTableCode values) (Tree.num n) &&
    r15APEdgesOkT (r15APTableCode values) (r15APList (r15APEdgeList G b))) = _
  rw [hlen, r15APEdgesOkT_list]
  by_cases hs : values.size = n
  · have hcheck : r15AffinePushCheckRaw G b (.table values) =
        (r15AffineCheck G b (r15AffineTableAssignment values hs)).1 := by
      rw [r15AffinePushCheckRaw, dite_eq_left hs]
    rw [hcheck]
    apply Bool.eq_iff_iff.2
    rw [(r15AffineCheck_exact G b _).1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    have hsrc (e : Fin m) : (G.src e).val < values.size := by rw [hs]; exact (G.src e).isLt
    have hdst (e : Fin m) : (G.dst e).val < values.size := by rw [hs]; exact (G.dst e).isLt
    constructor
    · rintro ⟨_, hall⟩ e
      have he := hall _ (List.mem_ofFn.2 ⟨e, rfl⟩)
      rw [r15APEdgeOkT_code values _ _ (hsrc e) (hdst e)] at he
      simpa [r15AffineTableAssignment] using he
    · intro hc
      refine ⟨hs, ?_⟩
      intro x hx
      unfold r15APEdgeList at hx
      obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hx
      rw [r15APEdgeOkT_code values _ _ (hsrc e) (hdst e)]
      simpa [r15AffineTableAssignment] using hc e
  · have hcheck : r15AffinePushCheckRaw G b (.table values) = false := by
      rw [r15AffinePushCheckRaw, dite_eq_right hs]
    rw [hcheck]
    simp [hs]

/-! ## Walk answers -/

theorem r15APGtF : gtBool false = Tree.leaf := rfl
theorem r15APGtT : gtBool true = Tree.stem Tree.leaf := rfl

theorem r15APWalkT_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (start : Fin n) : ∀ (steps : List (r15AffineForestStep m)) (cur : Fin n) (par : Bool),
      r15APWalkT (r15APList (r15APEdgeList G b)) (Tree.num start.val) (Tree.num cur.val)
          (gtBool par) (r15APList (steps.map r15APStepCode)) =
        match r15AffinePushFollow G b cur steps with
        | some r => if r.1 = start then gtBool (r15AffineXor par r.2) else .leaf
        | none => .leaf := by
  intro steps
  induction steps with
  | nil =>
    intro cur par
    by_cases h : cur = start
    · subst h
      simp [r15APWalkT, r15APList, r15AffinePushFollow]
    · have hne : Tree.num cur.val ≠ Tree.num start.val :=
        fun hh => h (Fin.ext (r15APNum_inj _ _ hh))
      simp [r15APWalkT, r15APList, r15AffinePushFollow, h, hne]
  | cons s steps ih =>
    intro cur par
    obtain ⟨e, dir⟩ := s
    have hn := r15APNthT_edges G b e
    cases dir with
    | false =>
      by_cases h : G.dst e = cur
      · subst h
        have hrec := ih (G.src e) (r15AffineXor (b e) par)
        cases hf : r15AffinePushFollow G b (G.src e) steps with
        | none =>
          rw [hf] at hrec
          simp [r15APWalkT, r15APList, r15APStepCode, hn, r15APEdgeCode, r15APGtF,
            r15APXorT_gtBool, hrec, r15AffinePushFollow, r15AffineForestFrom,
            r15AffineForestTo, hf]
        | some r =>
          rcases r with ⟨w, p⟩
          rw [hf] at hrec
          simp [r15APWalkT, r15APList, r15APStepCode, hn, r15APEdgeCode, r15APGtF,
            r15APXorT_gtBool, hrec, r15AffinePushFollow, r15AffineForestFrom,
            r15AffineForestTo, hf, r15APXor3]
      · have hne : Tree.num (G.dst e).val ≠ Tree.num cur.val :=
          fun hh => h (Fin.ext (r15APNum_inj _ _ hh))
        simp [r15APWalkT, r15APList, r15APStepCode, hn, r15APEdgeCode, r15APGtF,
          r15AffinePushFollow, r15AffineForestFrom, h, hne]
    | true =>
      by_cases h : G.src e = cur
      · subst h
        have hrec := ih (G.dst e) (r15AffineXor (b e) par)
        cases hf : r15AffinePushFollow G b (G.dst e) steps with
        | none =>
          rw [hf] at hrec
          simp [r15APWalkT, r15APList, r15APStepCode, hn, r15APEdgeCode, r15APGtT,
            r15APXorT_gtBool, hrec, r15AffinePushFollow, r15AffineForestFrom,
            r15AffineForestTo, hf]
        | some r =>
          rcases r with ⟨w, p⟩
          rw [hf] at hrec
          simp [r15APWalkT, r15APList, r15APStepCode, hn, r15APEdgeCode, r15APGtT,
            r15APXorT_gtBool, hrec, r15AffinePushFollow, r15AffineForestFrom,
            r15AffineForestTo, hf, r15APXor3]
      · have hne : Tree.num (G.src e).val ≠ Tree.num cur.val :=
          fun hh => h (Fin.ext (r15APNum_inj _ _ hh))
        simp [r15APWalkT, r15APList, r15APStepCode, hn, r15APEdgeCode, r15APGtT,
          r15AffinePushFollow, r15AffineForestFrom, h, hne]

/-! ## Exactness of the compiled verifier on serialized answers -/

theorem r15APChkRawT_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (raw : r15AffinePushRaw n m) :
    r15APChkRawT (r15APInstance G b) (r15APRawCode raw) =
      gtBool (r15AffinePushCheckRaw G b raw) := by
  cases raw with
  | table values =>
    unfold r15APChkRawT
    rw [ite_eq_left (r15APInstOkT_instance G b)]
    show gtBool (r15APChkTableT (r15APInstance G b) (r15APTableCode values)) = _
    rw [r15APChkTableT_code]
  | oddWalk start steps =>
    unfold r15APChkRawT
    rw [ite_eq_left (r15APInstOkT_instance G b)]
    show r15APWalkT (r15APList (r15APEdgeList G b)) (Tree.num start.val) (Tree.num start.val)
      (gtBool false) (r15APList (steps.map r15APStepCode)) =
        gtBool (r15AffinePushCheckOdd G b start steps)
    rw [r15APWalkT_code G b start steps start false]
    unfold r15AffinePushCheckOdd
    cases hf : r15AffinePushFollow G b start steps with
    | none => rfl
    | some r =>
      rcases r with ⟨w, p⟩
      by_cases hw : w = start
      · simp [hw]
      · simp [hw, gtBool]

/-- One EvalC run of the actual verifier tree on a serialized instance and
answer returns the native checker's Boolean, within an explicit bound. -/
theorem r15APVerifier_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (raw : r15AffinePushRaw n m) :
    ∃ N, Tree.EvalC r15APVerifier (.fork (r15APInstance G b) (r15APRawCode raw))
        (gtBool (r15AffinePushCheckRaw G b raw)) (N + 18) ∧
      N ≤ r15APRawBound (r15APInstance G b) (r15APRawCode raw) n := by
  obtain ⟨k, N, h, hN⟩ := r15APChkRaw_run r15APVProg r15APVProg_hyp'
    (r15APInstance G b) (r15APRawCode raw) n (r15APEndpointBound_instance G b)
  rw [r15APChkRawT_code] at h
  exact ⟨N, gcEntry_sim (show r15APVerifyProg[17]? = some r15APChkRawF from rfl) h, hN⟩

/-- The all-component solver's actual raw answer is accepted by one compiled
verifier run. The solver itself is still a native Lean function here. -/
theorem r15APVerifier_solver {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ N, Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt (N + 18) ∧
      N ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n := by
  have h := r15APVerifier_code G b (r15AffinePushSolveRaw G b)
  rw [r15AffinePushSolveRaw_checked] at h
  exact h

/-- Determinism: whatever serialized answer is supplied, a `tt` result from the
verifier tree certifies the native soundness statement of that answer. -/
theorem r15APVerifier_sound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (raw : r15AffinePushRaw n m) (steps : Nat)
    (h : Tree.EvalC r15APVerifier (.fork (r15APInstance G b) (r15APRawCode raw)) Tree.tt steps) :
    r15AffinePushRawSound G b raw := by
  obtain ⟨N, hrun, _⟩ := r15APVerifier_code G b raw
  have he := (Tree.EvalC.det h hrun).1
  apply r15AffinePushCheckRaw_sound
  cases hc : r15AffinePushCheckRaw G b raw with
  | true => rfl
  | false =>
    rw [hc] at he
    cases he

end Gat
end TreeCalculus

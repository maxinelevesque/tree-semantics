/-
# An actual tree backend, with producer and later-use provenance

`popTreeOfOrdinary` uses the existing executable fxEntry compiler, not
Classical.choose of a representability theorem. A finite PRec implementation
of the ordinary universal evaluator is a parameter; popBackend_exists proves
that the interface is inhabited. `popToTree` compiles the actual pco15 ordinary
output, and `popTree_counted_iff` relates its later use to counted source runs
on the SAME input. The producer theorem executes an actual supplied producer
code to return the raw compiled index as a tree numeral.

Not proved here. Existence of the fixed backend implementation is not a
uniform witness-selection algorithm from arbitrary Prop. The backend's tree
EvalC cost and the oracle ledger are separate; no physical time bound follows
from semantic equivalence. Arbitrary mathematical oracles are never installed
as executable local primitives.
-/
import TreeCalculusMathlib.PcaOraclePushDegree
import TreeCalculus.GatRun

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

/-- A fixed, finite universal implementation can be supplied once. -/
theorem popBackend_exists : ∃ u : PRec, ∀ c : Nat.Partrec.Code, ∀ n r,
    u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n := by
  obtain ⟨u, hu⟩ := prec_of_partrec₂ universal_partrec
  refine ⟨u, fun c n r => ?_⟩
  simpa only [Nat.unpair_pair, Denumerable.ofNat_encode] using hu (Encodable.encode c) n r

def popTreeBody (u : PRec) (c : Nat.Partrec.Code) : PRec :=
  PRec.c2 u (Tree.constP (Encodable.encode c)) (.proj 0)

theorem popTreeBody_correct (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (c : Nat.Partrec.Code) (n r : Nat) : (popTreeBody u c).Ev [n] r ↔ r ∈ c.eval n := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, hr⟩ := PRec.c2_inv h
    have hxc := PRec.Ev.det hx (Tree.constP_ev (Encodable.encode c) [n])
    have hyn := PRec.Ev.det hy (PRec.proj0 n [])
    subst x
    subst y
    exact (hu c n r).mp hr
  · intro h
    exact PRec.c2_ev (Tree.constP_ev _ _) (PRec.proj0 n []) ((hu c n r).mpr h)

def popTreeOfPRec (c : PRec) : Tree := Tree.fxEntry (Tree.prProg c) 5

/-- Exactness is proved for the explicit compiler output, not an existential tree. -/
theorem popTreeOfPRec_correct (c : PRec) (n : Nat) (v : Tree) :
    Tree.Eval (popTreeOfPRec c) (Tree.num n) v ↔
      ∃ r, v = Tree.num r ∧ c.Ev [n] r := by
  have hx := (Tree.fxCompile_exact (Tree.prProg c) (Tree.prProg_wf c)
    (f := 5) (body := .call 0 (.fork (Tree.quoteFO (Tree.encPR c)) (.fork (.var 0) .leaf)))
      (by rfl)).2 (Tree.num n) v
  rw [popTreeOfPRec, ← hx, Tree.prProg_entry_iff c]
  constructor
  · rintro ⟨b, hb, h⟩
    cases hb with
    | fork h1 h2 =>
      cases h1 with
      | var hv =>
        cases hv
        cases h2
        exact (Tree.prEval_iff rfl rfl rfl rfl c [n] v).mp h
  · intro h
    exact ⟨_, Tree.Run.fork (Tree.Run.var rfl) Tree.Run.leaf,
      (Tree.prEval_iff rfl rfl rfl rfl c [n] v).mpr h⟩

def popTreeOfOrdinary (u : PRec) (c : Nat.Partrec.Code) : Tree :=
  popTreeOfPRec (popTreeBody u c)

theorem popTreeOfOrdinary_correct (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (c : Nat.Partrec.Code) (n : Nat) (v : Tree) :
    Tree.Eval (popTreeOfOrdinary u c) (Tree.num n) v ↔
      ∃ r, v = Tree.num r ∧ r ∈ c.eval n := by
  simp only [popTreeOfOrdinary, popTreeOfPRec_correct, popTreeBody_correct u hu]

def popToTree (u : PRec) (q : Nat.Partrec.Code) (e : Nat) : Tree :=
  popTreeOfOrdinary u (pco15ToOrdinary q e)

theorem popTree_correct (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    {A : Nat → Bool} (q : Nat.Partrec.Code)
    (hq : ∀ n, q.eval n = pco14OracleFn A n) (e n : Nat) (v : Tree) :
    Tree.Eval (popToTree u q e) (Tree.num n) v ↔
      ∃ r, v = Tree.num r ∧ pco14App A e n r := by
  simp only [popToTree, popTreeOfOrdinary_correct u hu,
    pco15ToOrdinary_eval A q hq, pco14App]

/-- The input, output, source index and implementation are all bound together. -/
theorem popTree_counted_iff (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    {A : Nat → Bool} (q : Nat.Partrec.Code)
    (hq : ∀ n, q.eval n = pco14OracleFn A n) (e n : Nat) (v : Tree) :
    Tree.Eval (popToTree u q e) (Tree.num n) v ↔
      ∃ r w qs, v = Tree.num r ∧ popRun A e n r w qs := by
  rw [popTree_correct u hu q hq]
  constructor
  · rintro ⟨r, hv, hr⟩
    obtain ⟨w, qs, h⟩ := popRun_complete A e n r hr
    exact ⟨r, w, qs, hv, h⟩
  · rintro ⟨r, w, qs, hv, h⟩
    exact ⟨r, hv, popRun_sound h⟩

/-- Real tree-machine cost exists separately; it is NOT the abstract oracle bill. -/
theorem popTree_machine_run (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    {A : Nat → Bool} (q : Nat.Partrec.Code)
    (hq : ∀ n, q.eval n = pco14OracleFn A n) {e n r w : Nat} {qs : List Nat}
    (h : popRun A e n r w qs) : ∃ k,
      Tree.fxRun (3 * k + 1) (popToTree u q e) (Tree.num n) = some (Tree.num r, k) := by
  have ht := (popTree_correct u hu q hq e n (Tree.num r)).mpr ⟨r, rfl, popRun_sound h⟩
  obtain ⟨k, hk⟩ := ht.cost
  exact ⟨k, Tree.fxRun_complete hk (Nat.le_refl _)⟩

theorem popRawProducer_exists (q : Nat) : ∃ c : Nat.Partrec.Code, ∀ e,
    c.eval e = Part.some (pco15Subst q e) := by
  have hp := pco15Subst_primrec.comp (Primrec.const q) Primrec.id
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp.to_comp.partrec)
  exact ⟨c, fun e => congrFun hc e⟩

/-- Executing the supplied producer returns the SAME compiled raw index. -/
theorem popTree_producer (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (q : Nat) (c : Nat.Partrec.Code)
    (hc : ∀ e, c.eval e = Part.some (pco15Subst q e)) (e : Nat) (v : Tree) :
    Tree.Eval (popTreeOfOrdinary u c) (Tree.num e) v ↔
      v = Tree.num (pco15Subst q e) := by
  rw [popTreeOfOrdinary_correct u hu, hc]
  simp

/-- A producer followed by later use carries both provenances; neither is a
field of an assumed-correct artifact. Ordinary q realizes A with empty oracle. -/
theorem popTree_produce_use (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    {A : Nat → Bool} (q : Nat.Partrec.Code)
    (hq : ∀ n, q.eval n = pco14OracleFn A n)
    (c : Nat.Partrec.Code)
    (hc : ∀ e, c.eval e = Part.some (pco15Subst (pco14Embed q) e))
    {e n r w : Nat} {qs : List Nat} (h : popRun A e n r w qs) :
    Tree.Eval (popTreeOfOrdinary u c) (Tree.num e)
      (Tree.num (pco15Subst (pco14Embed q) e)) ∧
    pco14Embed (pco15ToOrdinary q e) = pco15Subst (pco14Embed q) e ∧
    Tree.Eval (popToTree u q e) (Tree.num n) (Tree.num r) ∧
      ∃ v ts, popService A (fun _ => false) (popDecode (pco14Embed q)) qs v ts ∧
        popRun (fun _ => false) (pco15Subst (pco14Embed q) e) n r (w + v) ts := by
  refine ⟨(popTree_producer u hu _ c hc e _).mpr rfl, pco15ToOrdinary_embed q e,
    (popTree_correct u hu q hq e n _).mpr ⟨r, rfl, popRun_sound h⟩, ?_⟩
  apply popSubst_run (pco14Embed q) (h := h)
  intro a
  rw [pco14Embed_eval, hq]

end TreeCalculus.Bridge

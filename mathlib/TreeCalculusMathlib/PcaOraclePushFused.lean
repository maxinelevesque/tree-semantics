/-
One compiled program produces and consumes a raw substituted index.
The data argument n is fixed at compilation, the source index e is dynamic.
-/
import TreeCalculusMathlib.PcaOraclePushTree
import TreeCalculusMathlib.PcaOracle15Collapse

namespace TreeCalculus.Bridge
set_option backward.isDefEq.respectTransparency false

def popRawBackend (b : PRec) :=
  ∀ i n r, b.Ev [i, n] r ↔ pco14App (fun _ => false) i n r

theorem popRawBackend_exists : ∃ b, popRawBackend b := by
  obtain ⟨b, hb⟩ := prec_of_partrec₂ (pco15Universal_partrec _ (Computable.const false))
  refine ⟨b, fun i n r => ?_⟩
  simpa only [Nat.unpair_pair, pco14App] using hb i n r

def popFusedBody (u b : PRec) (c : Nat.Partrec.Code) (n : Nat) :=
  PRec.c2 b (popTreeBody u c) (Tree.constP n)

theorem popFused_correct (u b : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (hb : popRawBackend b) {A : Nat → Bool} (q : Nat.Partrec.Code)
    (hq : ∀ n, q.eval n = pco14OracleFn A n)
    (c : Nat.Partrec.Code) (hc : ∀ e, c.eval e = Part.some (pco15Subst (pco14Embed q) e))
    (e n : Nat) (v : Tree) :
    Tree.Eval (popTreeOfPRec (popFusedBody u b c n)) (Tree.num e) v ↔
      ∃ r w qs, v = Tree.num r ∧ popRun A e n r w qs := by
  have hp : (popTreeBody u c).Ev [e] (pco15Subst (pco14Embed q) e) := by
    rw [popTreeBody_correct u hu, hc]
    simp
  have hs := pco15Subst_eval A (fun _ => false) (pco14Embed q)
    (fun i => by rw [pco14Embed_eval, hq]) e n
  rw [popTreeOfPRec_correct]
  constructor
  · rintro ⟨r, hv, h⟩
    obtain ⟨i, j, hi, hj, hr⟩ := PRec.c2_inv h
    cases PRec.Ev.det hp hi
    cases PRec.Ev.det (Tree.constP_ev n [e]) hj
    have h' := (hb _ _ _).mp hr
    rw [pco14App, hs] at h'
    obtain ⟨w, qs, hw⟩ := popRun_complete A e n r h'
    exact ⟨r, w, qs, hv, hw⟩
  · rintro ⟨r, w, qs, hv, hw⟩
    refine ⟨r, hv, PRec.c2_ev hp (Tree.constP_ev n [e]) ((hb _ _ _).mpr ?_)⟩
    rw [pco14App, hs]
    exact popRun_sound hw

end TreeCalculus.Bridge

import TreeCalculusMathlib.PcaOraclePushFused

namespace TreeCalculus.Bridge
set_option backward.isDefEq.respectTransparency false

/-- Both arguments are runtime data. The backend consumes the actual
substitution result without assuming a successful source run. -/
def popDynamic (u b l r : PRec) (c : Nat.Partrec.Code) :=
  popTreeOfPRec (PRec.c2 b (PRec.c1 (popTreeBody u c) l) r)

theorem popDynamic_exists (u b : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (hb : popRawBackend b) :
    ∃ l r : PRec, ∀ {A : Nat → Bool} (q : Nat.Partrec.Code),
      (∀ n, q.eval n = pco14OracleFn A n) →
      ∀ c : Nat.Partrec.Code, (∀ e, c.eval e = Part.some (pco15Subst (pco14Embed q) e)) →
      ∀ e n v, Tree.Eval (popDynamic u b l r c) (Tree.num (Nat.pair e n)) v ↔
        ∃ y w qs, v = Tree.num y ∧ popRun A e n y w qs := by
  obtain ⟨l, hl⟩ := prec_of_partrec (Partrec.nat_iff.mp
    (Computable.fst.comp Computable.unpair).partrec)
  obtain ⟨r, hr⟩ := prec_of_partrec (Partrec.nat_iff.mp
    (Computable.snd.comp Computable.unpair).partrec)
  refine ⟨l, r, ?_⟩
  intro A q hq c hc e n v
  have left : l.Ev [Nat.pair e n] e := (hl _ _).mpr (by simp)
  have right : r.Ev [Nat.pair e n] n := (hr _ _).mpr (by simp)
  rw [← popFused_correct u b hu hb q hq c hc, popDynamic, popTreeOfPRec_correct,
    popTreeOfPRec_correct]
  constructor
  · rintro ⟨y, hv, hy⟩
    obtain ⟨i, j, hi, hj, h⟩ := PRec.c2_inv hy
    obtain ⟨a, ha, ht⟩ := PRec.c1_inv hi
    cases PRec.Ev.det left ha
    cases PRec.Ev.det right hj
    exact ⟨y, hv, PRec.c2_ev ht (Tree.constP_ev n [e]) h⟩
  · rintro ⟨y, hv, hy⟩
    obtain ⟨i, j, hi, hj, h⟩ := PRec.c2_inv hy
    cases PRec.Ev.det (Tree.constP_ev n [e]) hj
    exact ⟨y, hv, PRec.c2_ev (PRec.c1_ev left hi) right h⟩

/-- One program for each computable oracle, with no externally provided
projections, producer, or evaluator correctness premises. -/
theorem popDynamic_computable (A : Nat → Bool) (hA : Computable A) :
    ∃ program : Tree, ∀ e n v,
      Tree.Eval program (Tree.num (Nat.pair e n)) v ↔
        ∃ y w qs, v = Tree.num y ∧ popRun A e n y w qs := by
  obtain ⟨u,hu⟩ := popBackend_exists
  obtain ⟨b,hb⟩ := popRawBackend_exists
  obtain ⟨l,r,run⟩ := popDynamic_exists u b hu hb
  obtain ⟨q,hq⟩ := Nat.Partrec.Code.exists_code.mp (pco15OracleFn_partrec A hA)
  obtain ⟨c,hc⟩ := popRawProducer_exists (pco14Embed q)
  exact ⟨popDynamic u b l r c, run (A := A) q (fun n => congrFun hq n) c hc⟩

end TreeCalculus.Bridge

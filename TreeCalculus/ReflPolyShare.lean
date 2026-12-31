/-
# Memoized execution of checked reflective programs

The existing `rptCheck` accepts the threaded-safe fold of `ReflPoly`. Its
compiled tree also has a polynomial bound in the memoizing semantics of
`Optimal`: **`rps_memo_poly`** constructs the run from any correct initial
memo and bounds every such run by the degree and coefficient extracted by
the checker. **`rps_disp_poly`** gives the corresponding memo-off bound. These
are Lean metatheorems about the actual compiled `fxEntry` tree; they are not
object-language certificates.

The count is `EvalMS`'s charged dispatches: memo hits, lookup and recording
are free. It is not a bound on table implementation, allocation, hashing, or
wall-clock time. The correspondence with disp's dispatch convention is the
model in `Optimal` [disp]. Dal Lago, Martini and Zorzi, *General ramified
recurrence is sound for polynomial time* (DICE 2010), establish soundness for
ramified recurrence using graph sharing; this bridge does not formalize their
system or identify its sharing cost with this evaluator.

Not proved here. This does not add a fold combining two independently
recursive results to `rptCheck`, nor prove polynomial time for such a language.
The existing fold has the output-size coefficient restriction described in
`ReflPoly`, not a syntactic ban on copying.
-/
import TreeCalculus.ReflPoly
import TreeCalculus.LaterStep
import TreeCalculus.Optimal

namespace TreeCalculus
namespace Tree

/-- The compiled checked function has a dispatch run bounded by its extracted
polynomial degree. -/
theorem rps_disp_poly {defs : List RptDef} {sigs : List RptSig}
    (h : rptCheck defs = some sigs) {f : Nat} {σ : RptSig}
    (hf : sigs[f]? = some σ) (n s : Tree) :
    ∃ r m, EvalDisp (fxEntry (rptProg defs) f) (fork n s) r m ∧
      m ≤ rptW (rptProg defs) * σ.st.coef * (size n + 1) ^ σ.st.deg + 18 := by
  obtain ⟨r, k, he, hk⟩ := rpt_poly_deg h hf n s
  obtain ⟨m, hd, hm⟩ := LaterStep.evalC_disp_le he
  exact ⟨r, m, hd, Nat.le_trans hm hk⟩

/-- Starting from any correct memo, a checked compiled function terminates;
every memoized run returns the same result and meets the extracted bound. -/
theorem rps_memo_poly {defs : List RptDef} {sigs : List RptSig}
    (h : rptCheck defs = some sigs) {f : Nat} {σ : RptSig}
    (hf : sigs[f]? = some σ) (n s : Tree) {M : Memo} (hM : MemoOK M) :
    ∃ r, (∃ m M', EvalMS .app M (fxEntry (rptProg defs) f) (fork n s) r m M') ∧
      ∀ r' m M', EvalMS .app M (fxEntry (rptProg defs) f) (fork n s) r' m M' →
        r' = r ∧ m ≤ rptW (rptProg defs) * σ.st.coef * (size n + 1) ^ σ.st.deg + 18 := by
  obtain ⟨r, k, hd, hk⟩ := rps_disp_poly h hf n s
  refine ⟨r, hd.memoS hM, ?_⟩
  intro r' m M' hm
  have hp := hm.le_disp hM hd
  exact ⟨hp.1, Nat.le_trans hp.2 hk⟩

end Tree
end TreeCalculus

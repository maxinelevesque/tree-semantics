/-
# Arbitrary recognized numeric problems have original ordered-word endpoints

The restricted proof recognizer syntactically recognizes both endpoint
codes at its unchanged global term budget. Numeric term-grammar inversion
reconstructs the two original monoid expressions at that same budget.

* **`gsa14FragValidG_endpoints`**: each recognized numeric proof problem's
  parsed endpoints satisfy the actual bounded syntax recognizer.
* **`gsa14FragValidG_codeImage`**: those arbitrary numeric endpoints are
  original `ginCodeTm` codes of expressions in the two-generator grammar.
* **`gsa14FragValidG_wordActions`**: their numeric decoder actions are the
  original ordered-word actions, with the leading sentinel retained at one.

Not proved here. This external syntactic image argument is not substituted
for the actual internal certificate soundness term.
-/
import TreeCalculus.GatSelfAcceptMonSyntaxInvert
import TreeCalculus.GatSelfAcceptFragFields
import TreeCalculus.GatSelfAcceptWordDecodeCode

namespace TreeCalculus
namespace Gat

local notation "A" => gskAlgOf gskNice

theorem gsa14FragAnds_true (bs : List Bool) : gsa14FragAnds A bs = true ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil =>
    constructor
    · intro _ b hb; cases hb
    · intro _; rfl
  | cons b bs ih =>
    cases b with
    | false =>
      constructor
      · intro h
        change (false : Bool) = true at h
        cases h
      · intro h
        have hf := h false (by simp)
        cases hf
    | true =>
      constructor
      · intro h q hq
        rcases List.mem_cons.mp hq with hq | hq
        · exact hq
        · exact ih.mp h q hq
      · intro h
        exact ih.mpr (fun q hq => h q (by simp [hq]))

theorem gsa14FragValidG_endpoints (n m x : Nat) (h : gsa14FragValidG m n x = true) :
    gsa14MonTOKG m (gsa14FragEqLeft A x) = true ∧ gsa14MonTOKG m (gsa14FragEqRight A x) = true := by
  cases n with
  | zero => cases h
  | succ n =>
    let jp := (A).r ((A).l x)
    let a := gsa14FragEqLeft A x
    let b := gsa14FragEqRight A x
    let body := gsa14FragRule A (gsa14MonTOKG m) (gsa14FragValidG m n) a b ((A).l ((A).r x)) ((A).r ((A).r x))
    let guards : List Bool := [(A).eq ((A).l ((A).l x)) ((A).num 3),
      (A).eq ((A).l jp) ((A).num (ginCodeCtx gsa14MonCtx2)),
      (A).eq (gskT3 A jp) ((A).num (ginCodeSrt Examples.Mon.M)), gsa14MonTOKG m a, gsa14MonTOKG m b, body]
    have hG : gsa14FragAnds A guards = true := h
    have hs := (gsa14FragAnds_true guards).1 hG
    constructor
    · exact hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    · exact hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

theorem gsa14FragValidG_codeImage (n m x : Nat) (h : gsa14FragValidG m n x = true) :
    ∃ a b : gsa14MonT, ginCodeTm (gsa14MonTerm a) = gsa14FragEqLeft A x ∧
      ginCodeTm (gsa14MonTerm b) = gsa14FragEqRight A x ∧ gsa14MonTHt a < m ∧ gsa14MonTHt b < m := by
  obtain ⟨hL, hR⟩ := gsa14FragValidG_endpoints n m x h
  obtain ⟨a, ha, hHA⟩ := gsa14MonTOKG_invert m _ hL
  obtain ⟨b, hb, hHB⟩ := gsa14MonTOKG_invert m _ hR
  exact ⟨a, b, ha, hb, hHA, hHB⟩

theorem gsa14FragValidG_wordActions (n m x : Nat) (h : gsa14FragValidG m n x = true) :
    ∃ a b : gsa14MonT, ginCodeTm (gsa14MonTerm a) = gsa14FragEqLeft A x ∧
      ginCodeTm (gsa14MonTerm b) = gsa14FragEqRight A x ∧
      (∀ z, gsa14WordDecG m (ginPair (gsa14FragEqLeft A x) z) = gsa14WordAct (gsa14MonWord a) z) ∧
      (∀ z, gsa14WordDecG m (ginPair (gsa14FragEqRight A x) z) = gsa14WordAct (gsa14MonWord b) z) := by
  obtain ⟨a, b, ha, hb, hHA, hHB⟩ := gsa14FragValidG_codeImage n m x h
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · intro z
    rw [← ha]
    exact gsa14WordDecG_code a m z hHA
  · intro z
    rw [← hb]
    exact gsa14WordDecG_code b m z hHB

/-- The leading-one action is faithful to ordered words for arbitrary recognized inputs. -/
theorem gsa14FragValidG_faithful (n m x : Nat) (h : gsa14FragValidG m n x = true) :
    ∃ a b : gsa14MonT, ginCodeTm (gsa14MonTerm a) = gsa14FragEqLeft A x ∧
      ginCodeTm (gsa14MonTerm b) = gsa14FragEqRight A x ∧
      (gsa14WordDecG m (ginPair (gsa14FragEqLeft A x) 1) =
        gsa14WordDecG m (ginPair (gsa14FragEqRight A x) 1) ↔ gsa14MonWord a = gsa14MonWord b) := by
  obtain ⟨a, b, ha, hb, hHA, hHB⟩ := gsa14FragValidG_codeImage n m x h
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← ha, ← hb]
  exact gsa14WordDec_faithful a b m m hHA hHB

end Gat
end TreeCalculus

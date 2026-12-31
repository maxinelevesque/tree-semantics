/-
# Actual proof-term extraction from the finite syntax-guard conjunctions

Each branch has a fixed finite list of syntactic guards. Selecting an entry
below constructs an actual conjunction-elimination term; an external index
only selects which fixed branch proof is being assembled.

* **`gsa14FragAndsNth`**: extract an actual proof of any selected guard from
  an actual proof of the literal finite conjunction.

Not proved here. Numeric fragment soundness or arbitrary-code grammar
inversion. No extraction of semantic truth is used.
-/
import TreeCalculus.GatSelfAcceptFragSyntax
import TreeCalculus.GatSelfAcceptWordSelect

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

theorem gsa14FragAnds_typed {g : Tm} (hg : GinT g Con) (bs : List Tm)
    (hbs : ∀ b, b ∈ bs → GinT b (TmS g (ginBo g))) :
    GinT (gsa14FragAnds (gskAlgT g) bs) (TmS g (ginBo g)) := by
  induction bs with
  | nil => exact ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)
  | cons b bs ih =>
    exact gskT_ifB hg (hbs b (by simp)) (ih (fun c hc => hbs c (by simp [hc]))) (ginT_false hg)

section
variable {g b : Tm} {bs : List Tm}

def gsa14FragAndsHead (hg : GinT g Con) (hb : GinT b (TmS g (ginBo g)))
    (hbs : ∀ c, c ∈ bs → GinT c (TmS g (ginBo g)))
    (p : gsa14BoolProof g (gsa14FragAnds (gskAlgT g) (b :: bs))) : gsa14BoolProof g b := by
  have ht := gsa14FragAnds_typed hg bs hbs
  exact ⟨hb, gseAplA g (gsa14Truth g (gsa14FragAnds (gskAlgT g) (b :: bs))) (gsa14Truth g b)
    (gsa14AndLeft g b (gsa14FragAnds (gskAlgT g) bs)) p.term,
    gseT_aplA hg (gsa14Truth_typed hg p.guard) (gsa14Truth_typed hg hb)
      (gsa14AndLeft_typed hg hb ht) p.typed⟩

def gsa14FragAndsTail (hg : GinT g Con) (hb : GinT b (TmS g (ginBo g)))
    (hbs : ∀ c, c ∈ bs → GinT c (TmS g (ginBo g)))
    (p : gsa14BoolProof g (gsa14FragAnds (gskAlgT g) (b :: bs))) :
    gsa14BoolProof g (gsa14FragAnds (gskAlgT g) bs) := by
  have ht := gsa14FragAnds_typed hg bs hbs
  exact ⟨ht, gseAplA g (gsa14Truth g (gsa14FragAnds (gskAlgT g) (b :: bs)))
    (gsa14Truth g (gsa14FragAnds (gskAlgT g) bs))
    (gsa14AndRight g b (gsa14FragAnds (gskAlgT g) bs)) p.term,
    gseT_aplA hg (gsa14Truth_typed hg p.guard) (gsa14Truth_typed hg ht)
      (gsa14AndRight_typed hg hb ht) p.typed⟩

end

/-- Select a guard with actual proof terms; out-of-range entries are the true proposition. -/
def gsa14FragAndsNth {g : Tm} (hg : GinT g Con) (bs : List Tm)
    (hbs : ∀ b, b ∈ bs → GinT b (TmS g (ginBo g))) (i : Nat)
    (p : gsa14BoolProof g (gsa14FragAnds (gskAlgT g) bs)) :
    gsa14BoolProof g (bs.getD i (ginTt g)) :=
  match bs, i with
  | [], _ => ⟨ginT_true hg, giRefl g (ginBo g) (ginTt g), ginT_refl hg (ginT_bool hg) (ginT_true hg)⟩
  | b :: bs, 0 => gsa14FragAndsHead hg (hbs b (by simp)) (fun c hc => hbs c (by simp [hc])) p
  | b :: bs, i + 1 => gsa14FragAndsNth hg bs (fun c hc => hbs c (by simp [hc])) i
      (gsa14FragAndsTail hg (hbs b (by simp)) (fun c hc => hbs c (by simp [hc])) p)

end Gat
end TreeCalculus

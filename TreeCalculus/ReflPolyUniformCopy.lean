/-
# A normal-budgeted tree copier with one affine safe state

**`rpu14Copy_mach`** constructs two exact copies by a fixed finite machine,
using at most twice the source tree's node count. **`rpu14Copy_checked`**
checks its actual FO step and clocked fold with safe coefficient one.
**`rpu14Copy_eval`** returns the literal pair of copies from its compiled
entry whenever the supplied, charged unary normal clock is sufficient.

Not proved here. This copier is an interpreter primitive, not an own-tier
interpreter or hierarchy theorem. Unfinished clocks return a leaf;
no unit-cost copying or sharing-based runtime convention is introduced.
-/
import TreeCalculus.ReflPolyUniformCode

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rpu14CopyActive (t k : Tree) : Tree := fork leaf (fork t k)
def rpu14CopyReturning (a b k : Tree) : Tree := fork (stem leaf) (fork a (fork b k))

def rpu14CopyRet (a b : Tree) : Tree → Tree
  | leaf => stem (fork a b)
  | stem _ => leaf
  | fork leaf k => rpu14CopyReturning (stem a) (stem b) k
  | fork (stem v) k => rpu14CopyActive v (fork (fork a b) k)
  | fork (fork a0 b0) k => rpu14CopyReturning (fork a0 a) (fork b0 b) k

def rpu14CopyStep : Tree → Tree
  | leaf => leaf
  | stem r => stem r
  | fork leaf (fork leaf k) => rpu14CopyRet leaf leaf k
  | fork leaf (fork (stem u) k) => rpu14CopyActive u (fork leaf k)
  | fork leaf (fork (fork u v) k) => rpu14CopyActive u (fork (stem v) k)
  | fork (stem leaf) (fork a (fork b k)) => rpu14CopyRet a b k
  | _ => leaf

def rpu14CopyIter : Nat → Tree → Tree
  | 0, c => c
  | m+1, c => rpu14CopyStep (rpu14CopyIter m c)

def rpu14CopyCost : Tree → Nat
  | leaf => 1
  | stem u => rpu14CopyCost u+2
  | fork u v => rpu14CopyCost u+rpu14CopyCost v+2

theorem rpu14CopyIter_add (a b : Nat) (c : Tree) :
    rpu14CopyIter (a+b) c=rpu14CopyIter b (rpu14CopyIter a c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change rpu14CopyStep (rpu14CopyIter (a+b) c)=
      rpu14CopyStep (rpu14CopyIter b (rpu14CopyIter a c))
    exact congrArg rpu14CopyStep ih

theorem rpu14CopyIter_done (m : Nat) (r : Tree) : rpu14CopyIter m (stem r)=stem r := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rpu14CopyIter,ih,rpu14CopyStep]

theorem rpu14Copy_mach (t : Tree) : ∀ k,
    rpu14CopyIter (rpu14CopyCost t) (rpu14CopyActive t k)=rpu14CopyRet t t k := by
  induction t with
  | leaf => intro k;rfl
  | stem u ih =>
    intro k
    rw [rpu14CopyCost,show rpu14CopyCost u+2=1+rpu14CopyCost u+1 by omega,
      rpu14CopyIter_add,rpu14CopyIter_add]
    change rpu14CopyStep (rpu14CopyIter (rpu14CopyCost u) (rpu14CopyActive u (fork leaf k)))=_
    rw [ih]
    rfl
  | fork u v ihu ihv =>
    intro k
    rw [rpu14CopyCost,show rpu14CopyCost u+rpu14CopyCost v+2=1+rpu14CopyCost u+rpu14CopyCost v+1 by omega,
      rpu14CopyIter_add,rpu14CopyIter_add,rpu14CopyIter_add]
    change rpu14CopyStep (rpu14CopyIter (rpu14CopyCost v)
      (rpu14CopyIter (rpu14CopyCost u) (rpu14CopyActive u (fork (stem v) k))))=_
    rw [ihu]
    change rpu14CopyStep (rpu14CopyIter (rpu14CopyCost v)
      (rpu14CopyActive v (fork (fork u u) k)))=_
    rw [ihv]
    rfl

theorem rpu14CopyCost_bound (t : Tree) : rpu14CopyCost t≤2*t.size := by
  induction t <;> simp_all only [rpu14CopyCost,size] <;> omega

theorem rpu14Copy_clock (m : Nat) (t : Tree) (hm : rpu14CopyCost t≤m) :
    rpu14CopyIter m (rpu14CopyActive t leaf)=stem (fork t t) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk,rpu14CopyIter_add,rpu14Copy_mach]
  exact rpu14CopyIter_done k (fork t t)

def rpu14CopyRetFO : FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) (.stem (.fork (.var 3) (.var 1))) .leaf (.case (.var 1) (.fork (.stem .leaf) (.fork (.stem (.var 5)) (.fork (.stem (.var 3)) (.var 0)))) (.fork .leaf (.fork (.var 0) (.fork (.fork (.var 6) (.var 4)) (.var 1)))) (.fork (.stem .leaf) (.fork (.fork (.var 1) (.var 7)) (.fork (.fork (.var 0) (.var 5)) (.var 2))))))))

def rpu14CopyStepFO : FO :=
  (.case (.var 0) .leaf (.stem (.var 0)) (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 1) (.call 0 (.fork .leaf (.fork .leaf (.fork .leaf (.var 0))))) (.fork .leaf (.fork (.var 0) (.fork .leaf (.var 1)))) (.fork .leaf (.fork (.var 1) (.fork (.stem (.var 0)) (.var 2)))))) (.case (.var 0) (.call 0 (.fork .leaf (.var 1))) .leaf .leaf) .leaf))

def rpu14CopyInitFO : FO :=
  (.fork .leaf (.fork (.var 0) .leaf))

def rpu14CopyOutFO : FO :=
  (.case (.call 3 (.fork (.var 1) (.var 0))) .leaf (.var 0) .leaf)

def rpu14CopyDefs : List RptDef :=
  [.plain rpu14CopyRetFO,.plain rpu14CopyInitFO,.plain rpu14CopyStepFO,
    .fold 1 2 2 .keep .keep .keep,.plain rpu14CopyOutFO]

def rpu14CopySigs : List RptSig := (rptCheck rpu14CopyDefs).getD []
def rpu14CopyProg : List FO := rptProg rpu14CopyDefs

theorem rpu14Copy_checked : rptCheck rpu14CopyDefs=some rpu14CopySigs := by decide +kernel

def rpu14CopyTree : Tree := fxEntry rpu14CopyProg 4

theorem rpu14CopyRet_run (n a b k : Tree) :
    Run rpu14CopyProg [fork n (fork a (fork b k))]
      ((RptDef.plain rpu14CopyRetFO).body 0) (rpu14CopyRet a b k) := by
  cases k with
  | leaf => repeat rpt_step
  | stem k => repeat rpt_step
  | fork frame k => cases frame <;> repeat rpt_step

def rpu14CopyRetPayload : Tree → Tree
  | fork a (fork b k) => rpu14CopyRet a b k
  | _ => leaf

theorem rpu14CopyRet_payload_run (n pl : Tree) :
    Run rpu14CopyProg [fork n pl] ((RptDef.plain rpu14CopyRetFO).body 0)
      (rpu14CopyRetPayload pl) := by
  cases pl with
  | leaf => repeat rpt_step
  | stem pl => repeat rpt_step
  | fork a bk =>
    cases bk with
    | leaf => repeat rpt_step
    | stem bk => repeat rpt_step
    | fork b k => exact rpu14CopyRet_run n a b k

theorem rpu14CopyStep_run (n c : Tree) :
    Run rpu14CopyProg [fork n c] ((RptDef.plain rpu14CopyStepFO).body 2)
      (rpu14CopyStep c) := by
  cases c with
  | leaf => repeat rpt_step
  | stem r => repeat rpt_step
  | fork mode pl =>
    cases mode with
    | leaf =>
      cases pl with
      | leaf => repeat rpt_step
      | stem pl => repeat rpt_step
      | fork t k =>
        cases t with
        | leaf =>
          have hr := rpu14CopyRet_run leaf leaf leaf k
          repeat rpt_step
        | stem u => repeat rpt_step
        | fork u v => repeat rpt_step
    | stem tag =>
      cases tag with
      | leaf =>
        have hr := rpu14CopyRet_payload_run leaf pl
        cases pl with
        | leaf => repeat rpt_step
        | stem pl => repeat rpt_step
        | fork a bk => cases bk <;> repeat rpt_step
      | stem tag => repeat rpt_step
      | fork a b => repeat rpt_step
    | fork a b => repeat rpt_step

theorem rpu14CopyInit_run (n s : Tree) :
    Run rpu14CopyProg [fork n s] ((RptDef.plain rpu14CopyInitFO).body 1)
      (rpu14CopyActive s leaf) := by
  repeat rpt_step

theorem rpu14CopyFold_run : ∀ (m : Nat) (p s : Tree),
    Run rpu14CopyProg [fork (fork (num m) p) s]
      (rptFoldBody 3 1 2 2 .keep .keep .keep)
      (rpu14CopyIter m (rpu14CopyActive s leaf))
  | 0,p,s => by
    have h0 := rpu14CopyInit_run (fork leaf p) s
    repeat rpt_step
  | m+1,p,s => by
    have ih := rpu14CopyFold_run m p s
    have hs := rpu14CopyStep_run (fork (stem (num m)) p)
      (rpu14CopyIter m (rpu14CopyActive s leaf))
    repeat rpt_step

theorem rpu14CopyOut_run (m : Nat) (p t : Tree) (hm : rpu14CopyCost t≤m) :
    Run rpu14CopyProg [fork (fork (num m) p) t]
      ((RptDef.plain rpu14CopyOutFO).body 4) (fork t t) := by
  have hf := rpu14CopyFold_run m p t
  rw [rpu14Copy_clock m t hm] at hf
  exact .caseFork (.var rfl)
    (.caseStem (.call (.fork (.var rfl) (.var rfl)) rfl hf) (.var rfl))

theorem rpu14Copy_eval (m : Nat) (p t : Tree) (hm : 2*t.size≤m) :
    Eval rpu14CopyTree (fork (fork (num m) p) t) (fork t t) := by
  apply (rpt_eval_iff rpu14Copy_checked (show rpu14CopyDefs[4]?=some (.plain rpu14CopyOutFO) from rfl) _ _).1
  exact rpu14CopyOut_run m p t (Nat.le_trans (rpu14CopyCost_bound t) hm)

theorem rpu14Copy_signature :
    ∃ σ, rpu14CopySigs[4]?=some σ ∧ σ.st.deg=1 ∧ σ.sz.deg=1 ∧ σ.c=1 := by
  decide +kernel

end Tree
end TreeCalculus

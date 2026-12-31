/-
# Free theorems across a split of a call answer

`SplitCalls` splits the answer of a call `h a`, for `h : D → Nat`, into `zero`
and `succ` where a run reads it, and proves that one run under assumptions
stands for every filling that meets them (`EvalR.fill`). Here are the converse
and parametricity. The converse is the analogue of `EvalA.answers_of_run`: under
the assumptions, with disp's answers, disp's evaluator finishes on the filled
inputs exactly when every call the run makes finishes, and then with the filled
result at the sealed count plus the charges. Parametricity is the analogue of
`EvalA.free`: what the split reads of an answer is whether it is `△` and whether
it is `△ △ w`, which is what the K-discard reads, so the agreement condition for
answers is `KAgree` itself, asked of the two fillings at each neutral the branch
splits (as `AgreeAt` is asked of two fillings at each hole `SplitParam` splits).
A run under assumptions writes, besides the answers of its calls, the
predecessor `ν △` of an answer `ν` assumed to be a successor (`res`); that is a
call no run makes, so its two fillings are related through `S`, which must
relate the predecessors of related successors. When `S`-related pairs are
functions this holds (`EvalR.free` derives it); when only hypotheses are called
it is a hypothesis (`EvalR.free_fo`), met by the full relation.

* `EvalR.answers_of_run`, `EvalR.run_eq`, `EvalR.fill_iff`, `EvalR.run_iff`   **the converse of
                                            `EvalR.fill`**: under the assumptions, disp's evaluator
                                            answers the filled inputs exactly when every call
                                            finishes, and then with the filled result, at the sealed
                                            count plus what disp charges for the calls
* `runSR_run_iff`, `runSR_run_iff_typed`    the same for the branch of the splitting walker's tree
                                            that a filling with typed answers takes
* `CalledR`, `appsIn_resolve`, `EvalR.appsIn`, `fill_relR`   the calls a run under assumptions
                                            writes, the predecessors among them, and filling its
                                            skeleton two ways
* `satN_of_agree`, `kagree_of_holds`        a filling whose answers look the same to the split
                                            (`KAgree`) as those of one meeting the assumptions meets
                                            them too; two that meet one assumption look the same
* `EvalR.free_sat`, `EvalR.free`, `EvalR.free_fo`   **parametricity across a split of an
                                            answer**: holes filled by `G`-related functions, answers
                                            agreeing at the neutrals the assumptions split, give the
                                            same run, with answers related by `SkN G S`
* `SDec.same_branch_iff`                    **agreement is exactly what is needed**: a filling takes
                                            the branch another takes if and only if their answers
                                            look the same to the split at every neutral it splits
* `runSR_free`, `runSR_free_fo`             **the form for the splitting walker**: related fillings
                                            whose answers agree take the same branch, run at its
                                            count plus the charges, to results related by `SkN G S`
* `ktestT_run_iff`                          `λh. △ (h △) △ △` finishes exactly when `h △` does, at
                                            `8` or `9` plus `kc h` of its cost
* `ktestT_free_gT`                          `△ △ △` and `△ (△ △ △) △`, both answering `zero`, take
                                            the same branch, at counts `8` and `9`
* `ansAgree_needed`                         **the agreement cannot be dropped**: `△ △ △` and
                                            `△ △ (△ △ △)`, answering `zero` and `succ zero`, meet every
                                            other hypothesis of `runSR_free_fo`, and its conclusion
                                            fails

Not proved here. The agreement is asked of the two fillings, at the neutrals the
branch of the first splits; there is no form for relations in which `S`
respecting `KAgree` gives it, as `hk` does in `EvalA.free`, since nothing ties the
neutrals in a branch's assumptions to the calls the branch makes (the walker
names only neutrals it meets, but that is not proved of `runSR`), and the
fillings of those neutrals are related by `S` only through such a tie. The free
theorems keep the hypothesis of `EvalN.free` that related hypotheses be functions
on all of `SkN G S`. `ansAgree_needed` is for `runSR_free_fo`, as
`kagree_needed` is for `EvalA.free_fo`; `runSR_free` asks also that `S`-related
pairs be functions, which the full relation does not meet, and no counterexample
for that form is given. What fails in `ansAgree_needed` is the branch and the
count, not the result: `ktestT` answers `△` on both. In `ktestT_run_iff`, `dispAns` answers `△`
where disp's evaluator does not finish, so the typing asks nothing of an `h`
whose `h △` does not finish; the theorem then says `ktestT h` does not finish.
-/
import TreeCalculus.SplitCalls

namespace TreeCalculus
namespace Tree

open NTree

/-! ## Calls terminate when the filled run does -/

namespace EvalR
variable {V : Type} [DecidableEq V] {E : List (NAssm V)}

/-- **Calls terminate when the filled run does.** If the assumptions hold and
disp's evaluator finishes on the filled inputs, a truthful `φ` answers every
call the run under the assumptions makes. -/
theorem answers_of_run {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E br a b r n cs) {σ : V → Tree} {φ : Tree → Tree → Tree × Nat}
    (hφ : Truthful φ) (hE : SatN σ φ E) {r' : Tree} {m' : Nat}
    (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m') : Answers σ φ cs := by
  induction h generalizing r' m' with
  | leaf z => exact fun _ hc => nomatch hc
  | stem u z => exact fun _ hc => nomatch hc
  | k y z => exact fun _ hc => nomatch hc
  | tleaf w x y => exact fun _ hc => nomatch hc
  | br _ _ ih => exact ih hr
  | brn _ => exact EvalN.answers_cons (hφ.answer hr) (fun _ hc => nomatch hc)
  | sk _ ih =>
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1 => exact ih h1
    | s h1 _ _ _ => exact ih h1
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 h1 hne h2 h3 ih1 ih2 ih3 =>
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1' =>
      have a1 := ih1 h1'
      obtain ⟨_, d1, _⟩ := (h1.fill_br σ φ a1 hE).2 rfl
      exact absurd (d1.det h1').1 (hne.fill σ φ _)
    | s h1' _ h2' h3' =>
      have a1 := ih1 h1'
      have a2 := ih2 h2'
      obtain ⟨_, d1, _⟩ := (h1.fill_br σ φ a1 hE).2 rfl
      obtain ⟨_, d2, _⟩ := (h2.fill_br σ φ a2 hE).2 rfl
      obtain ⟨e1, _⟩ := d1.det h1'
      obtain ⟨e2, _⟩ := d2.det h2'
      subst e1 e2
      exact EvalN.answers_append' (EvalN.answers_append' a1 a2) (ih3 h3')
  | tstem _ ih =>
    simp only [NTree.fill] at hr
    cases hr with
    | tstem h1 => exact ih h1
  | @tfork w x y u v yu r n1 n2 cs1 cs2 h1 _ ih1 ih2 =>
    simp only [NTree.fill] at hr
    cases hr with
    | tfork h1' h2' =>
      have a1 := ih1 h1'
      obtain ⟨e1, _⟩ := (h1.fill σ φ a1 hE).det h1'
      subst e1
      exact EvalN.answers_append' a1 (ih2 h2')
  | app _ => exact EvalN.answers_cons (hφ.answer hr) (fun _ hc => nomatch hc)

/-- **What the filled run answers.** Under the assumptions, with `φ` truthful,
whatever disp's evaluator answers on the filled inputs is the filled result, at
the sealed count plus what disp charges for the calls. -/
theorem run_eq {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false a b r n cs) {σ : V → Tree} {φ : Tree → Tree → Tree × Nat}
    (hφ : Truthful φ) (hE : SatN σ φ E) {r' : Tree} {m' : Nat}
    (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m') :
    r' = NTree.fill σ φ r ∧ m' = n + charges σ φ cs := by
  obtain ⟨e1, e2⟩ := (h.fill σ φ (h.answers_of_run hφ hE hr) hE).det hr
  exact ⟨e1.symm, e2.symm⟩

/-- **One run under assumptions stands for every terminating run that meets
them.** For a truthful `φ` under which the assumptions hold, disp's evaluator
finishes on the filled inputs exactly when every call the run makes finishes. -/
theorem fill_iff {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false a b r n cs) (σ : V → Tree) {φ : Tree → Tree → Tree × Nat}
    (hφ : Truthful φ) (hE : SatN σ φ E) :
    (∃ r' m', EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m') ↔
      (∀ c ∈ cs, ∃ r' m', EvalDisp (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg) r' m') := by
  constructor
  · rintro ⟨r', m', hr⟩ c hc
    exact ⟨_, _, h.answers_of_run hφ hE hr c hc⟩
  · intro hc
    exact ⟨_, _, h.fill σ φ (fun c h' => by
      obtain ⟨r', m', e⟩ := hc c h'
      exact hφ.answer e) hE⟩

/-- **The converse of `EvalR.fill`, in one statement.** For a truthful `φ` under
which the assumptions hold, disp's evaluator answers the filled inputs with `r'`
at cost `m'` exactly when every call the run makes finishes, `r'` is the filled
result, and `m'` is the sealed count plus what disp charges for the calls. -/
theorem run_iff {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false a b r n cs) (σ : V → Tree) {φ : Tree → Tree → Tree × Nat}
    (hφ : Truthful φ) (hE : SatN σ φ E) {r' : Tree} {m' : Nat} :
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m' ↔
      (∀ c ∈ cs, ∃ r'' m'', EvalDisp (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg) r'' m'') ∧
        r' = NTree.fill σ φ r ∧ m' = n + charges σ φ cs := by
  constructor
  · intro hr
    exact ⟨(h.fill_iff σ hφ hE).mp ⟨_, _, hr⟩, h.run_eq hφ hE hr⟩
  · rintro ⟨hc, rfl, rfl⟩
    obtain ⟨_, _, hr⟩ := (h.fill_iff σ hφ hE).mpr hc
    obtain ⟨e1, e2⟩ := h.run_eq hφ hE hr
    rw [e1, e2] at hr
    exact hr

end EvalR

section SplitWalker
variable {V : Type} [DecidableEq V]

/-- **The converse for the splitting walker.** Let the splitting walker answer
`a b` with the tree `T`, and let the filling `σ`, `φ`, with `φ` truthful, have
typed answers along the path it takes: disp's evaluator answers the filled
inputs with `r'` at cost `m'` exactly when every call of the branch the filling
takes finishes, `r'` is that branch's result filled, and `m'` is the branch's
count plus what disp charges for its calls. -/
theorem runSR_run_iff {ty : V → Bool} {fuel d : Nat} {a b : NTree V}
    {T : SDec V (Res V)} (h : runSR ty fuel d [] a b = some T) {σ : V → Tree}
    {φ : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hT : T.Typed σ φ) {r' : Tree} {m' : Nat} :
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m' ↔
      (∀ c ∈ (T.select σ φ).2.2.2,
          ∃ r'' m'', EvalDisp (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg) r'' m'') ∧
        r' = NTree.fill σ φ (T.select σ φ).2.1 ∧
        m' = (T.select σ φ).2.2.1 + charges σ φ (T.select σ φ).2.2.2 := by
  have hrun := runSR_sound ty fuel d [] a b T h _ (SDec.select_mem σ φ T)
  rw [List.nil_append] at hrun
  exact hrun.run_iff σ hφ (SDec.select_sat hφ.predOK T hT)

/-- `runSR_run_iff` for holes `ty` marks as functions to naturals on every
argument. -/
theorem runSR_run_iff_typed {ty : V → Bool} {fuel d : Nat} {a b : NTree V}
    {T : SDec V (Res V)} (h : runSR ty fuel d [] a b = some T) {σ : V → Tree}
    {φ : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hty : TypedAns ty σ φ)
    {r' : Tree} {m' : Nat} :
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m' ↔
      (∀ c ∈ (T.select σ φ).2.2.2,
          ∃ r'' m'', EvalDisp (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg) r'' m'') ∧
        r' = NTree.fill σ φ (T.select σ φ).2.1 ∧
        m' = (T.select σ φ).2.2.1 + charges σ φ (T.select σ φ).2.2.2 :=
  runSR_run_iff h hφ (SDec.typed_of_wt hty hφ.predOK T [] (runSR_wt h)
    (fun _ h => nomatch h) (fun _ h => nomatch h))

end SplitWalker

/-! ## Parametricity across a split of an answer -/

namespace NTree
variable {V : Type}

/-- `AppsIn` is monotone in the predicate on calls. -/
theorem appsIn_mono {P P' : NTree V → NTree V → Prop} (hP : ∀ f a, P f a → P' f a) :
    ∀ u : NTree V, AppsIn P u → AppsIn P' u
  | .leaf, _ => trivial
  | .stem u, h => appsIn_mono hP u h
  | .fork u v, ⟨hu, hv⟩ => ⟨appsIn_mono hP u hu, appsIn_mono hP v hv⟩
  | .hole _, _ => trivial
  | .app f a, ⟨h1, hf, ha⟩ => ⟨hP f a h1, appsIn_mono hP f hf, appsIn_mono hP a ha⟩

/-- A call written in a run under the assumptions `E`: a call of a neutral
allowed by `Q` that disp's evaluator answers under `σ` and `φ`, or the
predecessor `ν △` of the answer `ν` of a call, assumed in `E` to be a successor
(a call no run makes; `res` writes it). -/
def CalledR (Q : NTree V → Prop) (E : List (NAssm V)) (σ : V → Tree)
    (φ : Tree → Tree → Tree × Nat) (f a : NTree V) : Prop :=
  Called Q σ φ f a ∨ (a = .leaf ∧ (∃ f1 a1, f = .app f1 a1) ∧ (⟨f, false⟩ : NAssm V) ∈ E)

end NTree

/-- Rewriting by the assumptions writes only predecessors of neutrals assumed
to be successors. -/
theorem appsIn_resolve {V : Type} [DecidableEq V] {P : NTree V → NTree V → Prop}
    {E : List (NAssm V)}
    (hP : ∀ ν, (∃ f a, ν = .app f a) → (⟨ν, false⟩ : NAssm V) ∈ E → P ν .leaf) :
    ∀ (k : Nat) (ν : NTree V), (∃ f a, ν = .app f a) → AppsIn P ν → AppsIn P (resolve E k ν)
  | 0, _, _, h => h
  | k + 1, ν, hν, h => by
    simp only [resolve]
    split
    · exact h
    · exact trivial
    · rename_i hl
      exact ⟨trivial, appsIn_resolve hP k _ ⟨ν, .leaf, rfl⟩ ⟨hP ν hν (look_mem hl), h, trivial⟩⟩

namespace EvalR
variable {V : Type} [DecidableEq V] {E : List (NAssm V)}

/-- Every call is a call of a neutral. -/
theorem calls_neu {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E br a b r n cs) : ∀ c ∈ cs, isNeu c.fn = true := by
  induction h with
  | leaf | stem | k | tleaf => intro _ hc; nomatch hc
  | br _ _ ih => exact ih
  | brn hx => intro c hc; rcases List.mem_singleton.mp hc with rfl; exact hx
  | sk _ ih => exact ih
  | s _ _ _ _ ih1 ih2 ih3 =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ih1 c hc
      · exact ih2 c hc
    · exact ih3 c hc
  | tstem _ ih => exact ih
  | tfork _ _ ih1 ih2 =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih1 c hc
    · exact ih2 c hc
  | app hf => intro c hc; rcases List.mem_singleton.mp hc with rfl; exact hf

/-- A run under assumptions builds its result and its calls from its inputs,
the answers of its calls, and the predecessors of answers assumed to be
successors. -/
theorem appsIn {P : NTree V → NTree V → Prop}
    (hP : ∀ ν, (∃ f a, ν = .app f a) → (⟨ν, false⟩ : NAssm V) ∈ E → P ν .leaf)
    {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E br a b r n cs) (ha : AppsIn P a) (hb : AppsIn P b)
    (hc : ∀ c ∈ cs, P c.fn c.arg) :
    AppsIn P r ∧ ∀ c ∈ cs, AppsIn P c.fn ∧ AppsIn P c.arg := by
  induction h with
  | br _ _ ih => exact ih ha hb hc
  | @brn x z _ =>
    refine ⟨appsIn_resolve hP _ _ ⟨x, z, rfl⟩ ⟨hc _ (List.mem_singleton_self _), ha, hb⟩,
      fun c h => ?_⟩
    rcases List.mem_singleton.mp h with rfl
    exact ⟨ha, hb⟩
  | leaf z => exact ⟨hb, fun _ h => nomatch h⟩
  | stem u z => exact ⟨⟨ha, hb⟩, fun _ h => nomatch h⟩
  | k y z => exact ⟨ha.2, fun _ h => nomatch h⟩
  | tleaf w x y => exact ⟨ha.1.1, fun _ h => nomatch h⟩
  | sk _ ih =>
    obtain ⟨r1, c1⟩ := ih ha.1 hb hc
    exact ⟨r1.2, c1⟩
  | s _ _ _ _ ih1 ih2 ih3 =>
    have hc1 := fun c h => hc c (List.mem_append_left _ (List.mem_append_left _ h))
    have hc2 := fun c h => hc c (List.mem_append_left _ (List.mem_append_right _ h))
    have hc3 := fun c h => hc c (List.mem_append_right _ h)
    obtain ⟨r1, c1⟩ := ih1 ha.1 hb hc1
    obtain ⟨r2, c2⟩ := ih2 ha.2 hb hc2
    obtain ⟨r3, c3⟩ := ih3 r1 r2 hc3
    refine ⟨r3, fun c h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact c1 c h
      · exact c2 c h
    · exact c3 c h
  | tstem _ ih => exact ih ha.1.2 hb hc
  | tfork _ _ ih1 ih2 =>
    have hc1 := fun c h => hc c (List.mem_append_left _ h)
    have hc2 := fun c h => hc c (List.mem_append_right _ h)
    obtain ⟨r1, c1⟩ := ih1 ha.2 hb.1 hc1
    obtain ⟨r2, c2⟩ := ih2 r1 hb.2 hc2
    refine ⟨r2, fun c h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact c1 c h
    · exact c2 c h
  | @app f a _ =>
    refine ⟨appsIn_resolve hP _ _ ⟨f, a, rfl⟩ ⟨hc _ (List.mem_singleton_self _), ha, hb⟩,
      fun c h => ?_⟩
    rcases List.mem_singleton.mp h with rfl
    exact ⟨ha, hb⟩

end EvalR

/-- Under the successor assumption, the answer is `△ △` its predecessor. -/
theorem fill_of_succ {V : Type} {σ : V → Tree} {φ : Tree → Tree → Tree × Nat}
    {E : List (NAssm V)} (hE : SatN σ φ E) {ν : NTree V} (hm : (⟨ν, false⟩ : NAssm V) ∈ E) :
    NTree.fill σ φ ν = .fork .leaf (NTree.fill σ φ (.app ν .leaf)) :=
  hE _ hm

open NTree in
/-- A call written in a run under assumptions finishes, when the assumptions
hold. -/
theorem NTree.CalledR.run {V : Type} {Q : NTree V → Prop} {E : List (NAssm V)} {σ : V → Tree}
    {φ : Tree → Tree → Tree × Nat} (hE : SatN σ φ E) {f a : NTree V}
    (h : CalledR Q E σ φ f a) : ∃ r m, EvalDisp (fill σ φ f) (fill σ φ a) r m := by
  rcases h with ⟨_, h⟩ | ⟨rfl, _, hm⟩
  · exact h
  · rw [fill_of_succ hE hm]
    exact ⟨_, _, .k _ _⟩

open NTree in
/-- **Filling a skeleton of a run under assumptions two ways.** As `fill_rel`,
where the skeleton may also contain the predecessor of an answer assumed to be a
successor: if both fillings meet the assumptions and `S` relates the
predecessors of `S`-related successors, the fillings are related, by `G` at a
hole and by `S` at an answer or a predecessor. -/
theorem fill_relR {V : Type} {Q : NTree V → Prop} {E : List (NAssm V)}
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x))
    (hfun : ∀ f, Q f → ∀ g g', NeuRel G S f g g' → FunRel (SkN G S) S g g')
    (hpred : ∀ w w', S (.fork .leaf w) (.fork .leaf w') → S w w')
    (hE : SatN σ φ E) (hE' : SatN σ' φ' E) :
    ∀ u : NTree V, AppsIn (CalledR Q E σ φ) u →
      AppsIn (CalledR Q E σ' φ') u ∧ SkN G S (fill σ φ u) (fill σ' φ' u) ∧
        NeuRel G S u (fill σ φ u) (fill σ' φ' u)
  | .leaf, _ => ⟨trivial, .leaf, trivial⟩
  | .stem u, hu =>
    have ih := fill_relR hφ hφ' hσ hfun hpred hE hE' u hu
    ⟨ih.1, .stem ih.2.1, trivial⟩
  | .fork u v, ⟨hu, hv⟩ =>
    have ihu := fill_relR hφ hφ' hσ hfun hpred hE hE' u hu
    have ihv := fill_relR hφ hφ' hσ hfun hpred hE hE' v hv
    ⟨⟨ihu.1, ihv.1⟩, .fork ihu.2.1 ihv.2.1, trivial⟩
  | .hole x, _ => ⟨trivial, .hyp (hσ x), hσ x⟩
  | .app f a, ⟨hc, hf, ha⟩ => by
    obtain ⟨hf', _, nf⟩ := fill_relR hφ hφ' hσ hfun hpred hE hE' f hf
    obtain ⟨ha', ska, _⟩ := fill_relR hφ hφ' hσ hfun hpred hE hE' a ha
    rcases hc with ⟨hq, r, m, hr⟩ | ⟨rfl, ⟨f1, a1, rfl⟩, hm⟩
    · obtain ⟨r', m', hr', hs⟩ := hfun f hq _ _ nf _ _ ska r m hr
      have e : fill σ φ (.app f a) = r := congrArg Prod.fst (hφ _ _ _ _ hr)
      have e' : fill σ' φ' (.app f a) = r' := congrArg Prod.fst (hφ' _ _ _ _ hr')
      rw [e, e']
      exact ⟨⟨.inl ⟨hq, r', m', hr'⟩, hf', ha'⟩, .ans hs, hs⟩
    · have nf' : S (fill σ φ (.app f1 a1)) (fill σ' φ' (.app f1 a1)) := nf
      rw [fill_of_succ hE hm, fill_of_succ hE' hm] at nf'
      have hs := hpred _ _ nf'
      exact ⟨⟨.inr ⟨rfl, ⟨f1, a1, rfl⟩, hm⟩, hf', ha'⟩, .ans hs, hs⟩

/-- **The second filling meets the assumptions when its answers agree with the
first's.** If the first filling meets `E`, and at each neutral `E` assumes on
the two fillings look the same to the split (`KAgree`: both `△` or neither, both
`△ △ w` or neither), the second filling meets `E` too, when its `φ'` answers
predecessors. -/
theorem satN_of_agree {V : Type} {σ σ' : V → Tree} {φ φ' : Tree → Tree → Tree × Nat}
    {E : List (NAssm V)} (hφ' : PredOK φ') (hE : SatN σ φ E)
    (hag : ∀ A ∈ E, KAgree (NTree.fill σ φ A.val) (NTree.fill σ' φ' A.val)) : SatN σ' φ' E := by
  rintro ⟨ν, z⟩ hA
  have h1 := hE _ hA
  obtain ⟨k1, k2⟩ := hag _ hA
  cases z with
  | true => exact holds_zero.mpr (k2.mp (holds_zero.mp h1))
  | false =>
    have hk : isKLit (NTree.fill σ' φ' ν) = true := by
      rw [← k1, fill_of_succ hE hA]; rfl
    obtain ⟨w, hw⟩ := isKLit_iff.mp hk
    exact holds_succ hφ' hw

namespace EvalR
variable {V : Type} [DecidableEq V] {E : List (NAssm V)}

open NTree in
/-- **Parametricity under assumptions on answers, for fillings that meet them.**
Take a run under the assumptions `E` from `a` and `b` to the skeleton `t` at
count `n`, with calls `cs` (of neutrals allowed by `Q`), and two fillings `σ`,
`σ'` of its holes by `G`-related trees, with calls answered truthfully, both
meeting `E`. Suppose that pairs related by `G` at a hole, or by `S` at the answer
of a call allowed by `Q`, are functions from `SkN G S` to `S`; that `S` relates
the predecessors of `S`-related successors; and that the calls written in the
inputs are allowed and answer on the first side. If disp's evaluator answers the
first filling with `r` at cost `m`, then `r` is the first filling of `t`, `m` is
`n` plus what disp charges for the calls, disp's evaluator answers the second
filling with the second filling of `t` at `n` plus what it charges for the calls
there, and the two answers are related by `SkN G S`. -/
theorem free_sat {a b t : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false a b t n cs) {Q : NTree V → Prop} (hQ : ∀ c ∈ cs, Q c.fn)
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x))
    (hfun : ∀ f, Q f → ∀ g g', NeuRel G S f g g' → FunRel (SkN G S) S g g')
    (hpred : ∀ w w', S (.fork .leaf w) (.fork .leaf w') → S w w')
    (ha : AppsIn (Called Q σ φ) a) (hb : AppsIn (Called Q σ φ) b)
    (hE : SatN σ φ E) (hE' : SatN σ' φ' E)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  have Ans := h.answers_of_run hφ hE hr
  obtain ⟨e1, e2⟩ := (h.fill σ φ Ans hE).det hr
  have hP : ∀ ν, (∃ f a, ν = .app f a) → (⟨ν, false⟩ : NAssm V) ∈ E →
      CalledR Q E σ φ ν .leaf := fun _ hν hm => .inr ⟨rfl, hν, hm⟩
  have hcalls : ∀ c ∈ cs, CalledR Q E σ φ c.fn c.arg :=
    fun c hc => .inl ⟨hQ c hc, _, _, Ans c hc⟩
  obtain ⟨ht, hcs⟩ := h.appsIn hP (appsIn_mono (fun _ _ => .inl) a ha)
    (appsIn_mono (fun _ _ => .inl) b hb) hcalls
  have Ans' : Answers σ' φ' cs := fun c hc => by
    obtain ⟨⟨hc', _, _⟩, _⟩ := fill_relR hφ hφ' hσ hfun hpred hE hE' (.app c.fn c.arg)
      ⟨hcalls c hc, (hcs c hc).1, (hcs c hc).2⟩
    obtain ⟨_, _, e⟩ := hc'.run hE'
    exact hφ'.answer e
  refine ⟨e1.symm, e2.symm, h.fill σ' φ' Ans' hE', ?_⟩
  rw [← e1]
  exact (fill_relR hφ hφ' hσ hfun hpred hE hE' t ht).2.1

open NTree in
/-- **Parametricity across a split of an answer.** As `EvalN.free`, for a run
under assumptions on the answers of calls: if pairs related by `G` or `S` are
functions from `SkN G S` to `S`, the first filling meets the assumptions, and
at every neutral they assume on the two fillings look the same to the split
(`KAgree`), then the second filling meets the assumptions too, and the
conclusion of `free_sat` holds. -/
theorem free {a b t : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false a b t n cs) {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' ∨ S g g' → FunRel (SkN G S) S g g')
    (ha : AppsIn (Called (fun f => isNeu f = true) σ φ) a)
    (hb : AppsIn (Called (fun f => isNeu f = true) σ φ) b) (hE : SatN σ φ E)
    (hag : ∀ A ∈ E, KAgree (NTree.fill σ φ A.val) (NTree.fill σ' φ' A.val))
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    SatN σ' φ' E ∧ r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  have hfun' : ∀ f : NTree V, isNeu f = true → ∀ g g', NeuRel G S f g g' →
      FunRel (SkN G S) S g g' := by
    intro f hf g g' hn
    match f, hf, hn with
    | .hole _, _, hn => exact hfun g g' (.inl hn)
    | .app _ _, _, hn => exact hfun g g' (.inr hn)
  have hpred : ∀ w w', S (.fork .leaf w) (.fork .leaf w') → S w w' := by
    intro w w' hs
    obtain ⟨r', m', hr', hs'⟩ := hfun _ _ (.inr hs) .leaf .leaf .leaf w 1 (.k _ _)
    cases hr'
    exact hs'
  have hE' := satN_of_agree hφ'.predOK hE hag
  exact ⟨hE', h.free_sat h.calls_neu hφ hφ' hσ hfun' hpred ha hb hE hE' hr⟩

open NTree in
/-- **Parametricity across a split of an answer, when only hypotheses are
called.** If every call the run makes is a call of a hole, it suffices that pairs
related by `G` are functions from `SkN G S` to `S`, and that `S` relates the
predecessors of `S`-related successors (any `S` that relates everything will
do). The conclusion is that of `free`. -/
theorem free_fo {a b t : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalR E false a b t n cs) (hcs : ∀ c ∈ cs, ∃ x, c.fn = .hole x)
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' → FunRel (SkN G S) S g g')
    (hpred : ∀ w w', S (.fork .leaf w) (.fork .leaf w') → S w w')
    (ha : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) a)
    (hb : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) b) (hE : SatN σ φ E)
    (hag : ∀ A ∈ E, KAgree (NTree.fill σ φ A.val) (NTree.fill σ' φ' A.val))
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    SatN σ' φ' E ∧ r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  have hfun' : ∀ f : NTree V, (∃ x, f = .hole x) → ∀ g g', NeuRel G S f g g' →
      FunRel (SkN G S) S g g' := by
    rintro f ⟨x, rfl⟩ g g' hn
    exact hfun g g' hn
  have hE' := satN_of_agree hφ'.predOK hE hag
  exact ⟨hE', h.free_sat hcs hφ hφ' hσ hfun' hpred ha hb hE hE' hr⟩

end EvalR

/-! ## Parametricity across the splitting walker's tree -/

/-- Two fillings that meet one assumption look the same to the split at its
neutral. -/
theorem kagree_of_holds {V : Type} {σ σ' : V → Tree} {φ φ' : Tree → Tree → Tree × Nat}
    {A : NAssm V} (h : A.Holds σ φ) (h' : A.Holds σ' φ') :
    KAgree (NTree.fill σ φ A.val) (NTree.fill σ' φ' A.val) := by
  obtain ⟨ν, z⟩ := A
  cases z with
  | true =>
    rw [holds_zero.mp h, holds_zero.mp h']
    exact ⟨rfl, Iff.rfl⟩
  | false =>
    have e : NTree.fill σ φ ν = .fork .leaf _ := h
    have e' : NTree.fill σ' φ' ν = .fork .leaf _ := h'
    simp only [e, e']
    exact ⟨rfl, ⟨(fun h => nomatch h), (fun h => nomatch h)⟩⟩

/-- **Agreement is exactly what is needed.** For any decision tree `T` (the
splitting walker's, say), and two fillings, whose `φ` and `φ'` answer
predecessors, with typed answers along the paths they take: the second takes the
branch the first takes exactly when, at every neutral that branch's assumptions
split, the two fillings look the same to the split (`KAgree`). -/
theorem SDec.same_branch_iff {V α : Type} {T : SDec V α} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : PredOK φ) (hφ' : PredOK φ')
    (hT : T.Typed σ φ) (hT' : T.Typed σ' φ') :
    T.select σ' φ' = T.select σ φ ↔
      ∀ A ∈ (T.select σ φ).1, KAgree (NTree.fill σ φ A.val) (NTree.fill σ' φ' A.val) := by
  constructor
  · intro e A hA
    have h1 := SDec.select_sat hφ T hT A hA
    have h2 := SDec.select_sat hφ' T hT' A (e ▸ hA)
    exact kagree_of_holds h1 h2
  · intro hag
    exact (SDec.eq_select_of_sat T _ (SDec.select_mem σ φ T)
      (satN_of_agree hφ' (SDec.select_sat hφ T hT) hag)).symm

section SplitWalker
variable {V : Type} [DecidableEq V]

/-- **Parametricity across the splitting walker's tree.** Let the splitting
walker answer `a b` with the tree `T`. Take two fillings `σ`, `σ'` of its holes by
`G`-related trees, with calls answered truthfully, the first with typed answers
along the path it takes. Suppose that pairs related by `G` or `S` are functions
from `SkN G S` to `S`, that the calls written in the inputs are of neutrals and
answer on the first side, and that at every neutral the first filling's branch
splits, the two fillings look the same to the split (`KAgree`). If disp's
evaluator answers the first filling with `r` at cost `m`, then the second filling
takes the same branch; `r` is that branch's result filled, at its count plus
what disp charges for its calls; disp's evaluator answers the second filling with
the branch's result filled the second way, at the branch's count plus what disp
charges there; and the two answers are related by `SkN G S`. -/
theorem runSR_free {ty : V → Bool} {fuel d : Nat} {a b : NTree V}
    {T : SDec V (Res V)} (h : runSR ty fuel d [] a b = some T) {G S : Tree → Tree → Prop}
    {σ σ' : V → Tree} {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' ∨ S g g' → FunRel (SkN G S) S g g')
    (ha : AppsIn (Called (fun f => isNeu f = true) σ φ) a)
    (hb : AppsIn (Called (fun f => isNeu f = true) σ φ) b) (hT : T.Typed σ φ)
    (hag : ∀ A ∈ (T.select σ φ).1, KAgree (NTree.fill σ φ A.val) (NTree.fill σ' φ' A.val))
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    T.select σ' φ' = T.select σ φ ∧
      r = NTree.fill σ φ (T.select σ φ).2.1 ∧
      m = (T.select σ φ).2.2.1 + charges σ φ (T.select σ φ).2.2.2 ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' (T.select σ φ).2.1)
        ((T.select σ φ).2.2.1 + charges σ' φ' (T.select σ φ).2.2.2) ∧
      SkN G S r (NTree.fill σ' φ' (T.select σ φ).2.1) := by
  have hm := SDec.select_mem σ φ T
  have hrun := runSR_sound ty fuel d [] a b T h _ hm
  rw [List.nil_append] at hrun
  obtain ⟨hE', rest⟩ := hrun.free hφ hφ' hσ hfun ha hb (SDec.select_sat hφ.predOK T hT) hag hr
  exact ⟨(SDec.eq_select_of_sat T _ hm hE').symm, rest⟩

/-- **The same, when the branch calls only hypotheses**: then only pairs related
by `G` need be functions, and `S` need only relate the predecessors of related
successors. -/
theorem runSR_free_fo {ty : V → Bool} {fuel d : Nat} {a b : NTree V}
    {T : SDec V (Res V)} (h : runSR ty fuel d [] a b = some T) {G S : Tree → Tree → Prop}
    {σ σ' : V → Tree} {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' → FunRel (SkN G S) S g g')
    (hpred : ∀ w w', S (.fork .leaf w) (.fork .leaf w') → S w w')
    (hcs : ∀ c ∈ (T.select σ φ).2.2.2, ∃ x, c.fn = .hole x)
    (ha : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) a)
    (hb : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) b) (hT : T.Typed σ φ)
    (hag : ∀ A ∈ (T.select σ φ).1, KAgree (NTree.fill σ φ A.val) (NTree.fill σ' φ' A.val))
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    T.select σ' φ' = T.select σ φ ∧
      r = NTree.fill σ φ (T.select σ φ).2.1 ∧
      m = (T.select σ φ).2.2.1 + charges σ φ (T.select σ φ).2.2.2 ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' (T.select σ φ).2.1)
        ((T.select σ φ).2.2.1 + charges σ' φ' (T.select σ φ).2.2.2) ∧
      SkN G S r (NTree.fill σ' φ' (T.select σ φ).2.1) := by
  have hm := SDec.select_mem σ φ T
  have hrun := runSR_sound ty fuel d [] a b T h _ hm
  rw [List.nil_append] at hrun
  obtain ⟨hE', rest⟩ := hrun.free_fo hcs hφ hφ' hσ hfun hpred ha hb
    (SDec.select_sat hφ.predOK T hT) hag hr
  exact ⟨(SDec.eq_select_of_sat T _ hm hE').symm, rest⟩

end SplitWalker

/-! ## Examples -/

/-- The split tree of `λh. △ (h △) △ △` (`ktestT_split`). -/
def ktestTree : SDec Unit (Res Unit) :=
  .split hLeaf (.done (.leaf, 8, [⟨.hole (), .leaf, true⟩]))
    (.done (.leaf, 9, [⟨.hole (), .leaf, true⟩]))

/-- The splitting walker answers `λh. △ (h △) △ △`, with `h : Nat → Nat`, with
`ktestTree`. -/
theorem ktestT_runSR :
    runSR (fun _ => true) 300 4 [] (NTree.ofTree ktestT : NTree Unit) (.hole ()) =
      some ktestTree :=
  ktestT_split.2.2.2

/-- `△ △ (△ △ △)`: the constant function answering `succ zero`. -/
def gK1 : Tree := .fork .leaf (.fork .leaf .leaf)

/-- **`λh. △ (h △) △ △` finishes exactly when `h △` does.** For any `h` whose
answer on `△`, as disp answers it, is a natural (`dispAns` answers `△` where
disp's evaluator does not finish, so this asks nothing there), disp's evaluator
answers `ktestT h` with `r'` at cost `m'` exactly when it answers `h △`, `r'` is
`△`, and `m'` is `8` or `9`, as that answer is `zero` or not, plus `kc h` of its
cost. -/
theorem ktestT_run_iff {h r' : Tree} {m' : Nat} (hn : IsNat (dispAns h .leaf).1) :
    EvalDisp ktestT h r' m' ↔ (∃ r m, EvalDisp h .leaf r m) ∧ r' = .leaf ∧
      m' = (if (dispAns h .leaf).1 = .leaf then 8 else 9) + kc h (dispAns h .leaf).2 := by
  have hT : ktestTree.Typed (fun _ => h) dispAns :=
    ⟨hn, by split <;> trivial⟩
  have := runSR_run_iff ktestT_runSR (σ := fun _ => h) dispAns_truthful hT (r' := r') (m' := m')
  simp only [NTree.fill_ofTree, NTree.fill] at this
  rw [this]
  by_cases hz : (dispAns h .leaf).1 = .leaf <;>
    simp [ktestTree, SDec.select, hLeaf, NTree.fill, hz, charges, charge]

/-- `△ △ △` answers `zero` on `△`, at cost `1`. -/
theorem dispAns_gK : dispAns gK .leaf = (.leaf, 1) := dispAns_truthful _ _ _ _ (.k _ _)

/-- `△ △ (△ △ △)` answers `succ zero` on `△`, at cost `1`. -/
theorem dispAns_gK1 : dispAns gK1 .leaf = (.fork .leaf .leaf, 1) :=
  dispAns_truthful _ _ _ _ (.k _ _)

/-- `△ (△ △ △) △` answers `zero` on `△`, at cost `1`. -/
theorem dispAns_gT : dispAns gT .leaf = (.leaf, 1) := dispAns_truthful _ _ _ _ (.tleaf _ _ _)

/-- **Related hypotheses whose answers agree take the same branch.** `△ △ △`
and `△ (△ △ △) △` both answer `zero` on `△`, but only the first is written as
a constant function. Related by `G`, with `S` relating everything, they meet
every hypothesis of `runSR_free_fo`, so `λh. △ (h △) △ △` takes the zero branch
on both, and on the second it answers `△` at the branch's count `8` plus the
charge `kc (△ (△ △ △) △) 1 = 1` for the call, which disp's evaluator confirms. -/
theorem ktestT_free_gT :
    ktestTree.select (fun _ => gT) dispAns = ktestTree.select (fun _ => gK) dispAns ∧
    EvalDisp ktestT gT .leaf 9 ∧
    runDisp 50 ktestT gK = some (.leaf, 8) ∧ runDisp 50 ktestT gT = some (.leaf, 9) := by
  have r0 : runDisp 50 ktestT gK = some (.leaf, 8) := by decide
  have r1 : runDisp 50 ktestT gT = some (.leaf, 9) := by decide
  have hr : EvalDisp (NTree.fill (fun _ => gK) dispAns (NTree.ofTree ktestT : NTree Unit))
      (NTree.fill (fun _ => gK) dispAns (.hole ())) .leaf 8 := by
    rw [NTree.fill_ofTree]; exact runDisp_sound 50 _ _ _ _ r0
  have hsel : ktestTree.select (fun _ => gK) dispAns =
      ([⟨hLeaf, true⟩], (.leaf, 8, [⟨.hole (), .leaf, true⟩])) := by
    simp [ktestTree, SDec.select, hLeaf, NTree.fill, dispAns_gK]
  obtain ⟨e, _, _, h2, _⟩ := runSR_free_fo ktestT_runSR (G := fun g g' => g = gK ∧ g' = gT)
    (S := fun _ _ => True) (σ' := fun _ => gT) dispAns_truthful dispAns_truthful
    (fun _ => ⟨rfl, rfl⟩)
    (by
      rintro g g' ⟨rfl, rfl⟩ a a' _ r m _
      obtain ⟨r', m', h'⟩ := gT_total a'
      exact ⟨r', m', h', trivial⟩)
    (fun _ _ _ => trivial)
    (by rw [hsel]; intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨(), rfl⟩)
    (NTree.appsIn_ofH _ _) trivial
    ⟨by simp [hLeaf, NTree.fill, dispAns_gK]; exact .zero, by
      simp [hLeaf, NTree.fill, dispAns_gK, SDec.Typed]⟩
    (by
      rw [hsel]; intro A hA; rcases List.mem_singleton.mp hA with rfl
      simp only [hLeaf, NTree.fill, dispAns_gK, dispAns_gT]
      exact ⟨rfl, Iff.rfl⟩)
    hr
  refine ⟨e, ?_, r0, r1⟩
  rw [hsel] at h2
  have hk : kc gT 1 = 1 := rfl
  simpa [NTree.fill_ofTree, NTree.fill, charges, charge, dispAns_gT, hk] using h2

/-- **The agreement cannot be dropped.** `△ △ △` and `△ △ (△ △ △)` are
constant functions answering `zero` and `succ zero`. Related by `G`, with `S`
relating everything, they meet every hypothesis of `runSR_free_fo` except the
agreement at the answer `h △` that the branch of the first splits: `G`-related
pairs are functions from `SkN G S` to `S`, `S` relates predecessors, the branch
calls only the hole, the first filling has typed answers, and disp's evaluator
answers `λh. △ (h △) △ △` on it. The conclusion fails: the second filling takes
the other branch, and disp's evaluator does not answer it with the first branch's
result at the first branch's count plus its charges (it answers `△` at `9`, not
`8`). -/
theorem ansAgree_needed :
    let G : Tree → Tree → Prop := fun g g' => g = gK ∧ g' = gK1
    let S : Tree → Tree → Prop := fun _ _ => True
    (∀ g g', G g g' → FunRel (SkN G S) S g g') ∧
    (∀ w w', S (.fork .leaf w) (.fork .leaf w') → S w w') ∧
    (∀ c ∈ (ktestTree.select (fun _ => gK) dispAns).2.2.2, ∃ x, c.fn = .hole x) ∧
    ktestTree.Typed (fun _ => gK) dispAns ∧
    (∃ r m, EvalDisp ktestT gK r m) ∧
    ¬ (∀ A ∈ (ktestTree.select (fun _ => gK) dispAns).1,
        KAgree (NTree.fill (fun _ => gK) dispAns A.val)
          (NTree.fill (fun _ => gK1) dispAns A.val)) ∧
    ktestTree.select (fun _ => gK1) dispAns ≠ ktestTree.select (fun _ => gK) dispAns ∧
    ¬ EvalDisp ktestT gK1
        (NTree.fill (fun _ => gK1) dispAns (ktestTree.select (fun _ => gK) dispAns).2.1)
        ((ktestTree.select (fun _ => gK) dispAns).2.2.1 +
          charges (fun _ => gK1) dispAns (ktestTree.select (fun _ => gK) dispAns).2.2.2) ∧
    runDisp 50 ktestT gK = some (.leaf, 8) ∧ runDisp 50 ktestT gK1 = some (.leaf, 9) := by
  intro G S
  have r0 : runDisp 50 ktestT gK = some (.leaf, 8) := by decide
  have r1 : runDisp 50 ktestT gK1 = some (.leaf, 9) := by decide
  have hsel : ktestTree.select (fun _ => gK) dispAns =
      ([⟨hLeaf, true⟩], (.leaf, 8, [⟨.hole (), .leaf, true⟩])) := by
    simp [ktestTree, SDec.select, hLeaf, NTree.fill, dispAns_gK]
  have hsel' : ktestTree.select (fun _ => gK1) dispAns =
      ([⟨hLeaf, false⟩], (.leaf, 9, [⟨.hole (), .leaf, true⟩])) := by
    simp [ktestTree, SDec.select, hLeaf, NTree.fill, dispAns_gK1]
  rw [hsel, hsel']
  refine ⟨?_, fun _ _ _ => trivial, ?_, ?_, ⟨_, _, runDisp_sound 50 _ _ _ _ r0⟩, ?_, ?_, ?_, r0, r1⟩
  · rintro g g' ⟨rfl, rfl⟩ a a' _ r m _
    exact ⟨_, _, .k _ _, trivial⟩
  · intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨(), rfl⟩
  · exact ⟨by simp [hLeaf, NTree.fill, dispAns_gK]; exact .zero, by
      simp [hLeaf, NTree.fill, dispAns_gK, SDec.Typed]⟩
  · intro h
    have := (h _ (List.mem_singleton_self _)).2
    simp [hLeaf, NTree.fill, dispAns_gK, dispAns_gK1] at this
  · intro e
    cases e
  · intro h
    simp only [NTree.fill, charges, charge, List.map, List.sum_cons, List.sum_nil, ite_true,
      dispAns_gK1] at h
    have := (h.det (runDisp_sound 50 _ _ _ _ r1)).2
    simp [kc, isKLit, gK1] at this

end Tree
end TreeCalculus

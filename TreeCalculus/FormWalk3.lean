/-
# The type of an `Elim` frame, formed symbolically

`FormWalk2` models the walker's `Elim` frame on a neutral (`walker_push`) and
proves it sound (`elimFrame_sound`): with the arms judged at the gate's types,
at every member filling the hypothesis, the frame's instance (the eliminator
run on the member) is a member of the motive's type there. The frame's type,
the motive at the hypothesis, is not formed there; soundness is stated at
every filling. Here it is formed symbolically, as `FormWalk2`'s phase 1
(`formSearch`) forms a codomain: the motive `B` is run on the hypothesis
symbol by the symbolic machine, split where `B` needs the hypothesis's shape,
and on each branch the formed type is the value the run finishes with, which
may still mention the symbol (`formTys`, `frameTys`). Forming is sound and
covers every filling: at each typed filling some branch's formed type, under a
branch filling that gives the branch's input the hypothesis's value, is the
instance of `B` at that value (`formTys_sound`, `formTys_hyp`). With
`elimFrame_sound`, the frame's instance is a member of the formed type of the
branch the member follows (`elimFrame_formed_sound`).

**Judging the frame against a claim's codomain.** The walker types the frame by
the motive at the hypothesis; a claim `Π h. C h` whose body is the eliminator
needs that type to be the codomain's. The judge (`judgeFrame`) forms both at
once, running `pairT B C` on the hypothesis symbol, and accepts when on every
branch the two formed types are the same value (`sameTy`). Sound: with the arms
judged, the eliminator inhabits `Π h. C h`, totally (`judgeFrame_sound`).

* `collect`, `collect_mem`          all of a list of options, and what it collects
* `formTys`, `formTys_sound`        **forming a type symbolically**, branch by branch, with the
                                    branch's input; at every typed filling a branch's formed
                                    type is the instance of the run's answer
* `hypFill`, `typed_hypFill`, `inst_hyp`, `instM_hyp`, `answered_hyp`, `eval_of_start`,
  `formTys_hyp`                     from a hypothesis symbol: every member is the input of a
                                    branch, and the motive at the member evaluates to the
                                    instance of that branch's formed type
* `frameTys`, `elimFrame_formed_sound`   **the frame against its formed type**: the walker
                                    pushes the frame, and at every member the frame's instance is
                                    a member of the formed type on the member's branch
* `sameTy`, `judgeFrame`, `sameTy_inst`, `judgeFrame_sound`   **the judge of a frame against a
                                    claim's codomain**, and its soundness
* `natHead`, `boolMotive'`, `eqSelfL`, `frameTys_examples`, `judgeFrame_examples`   the formed
                                    types for `Bool` (split: `Eq true true`, `Tree`) and `Nat`
                                    (`Eq h h`, no split; and a motive that splits `zero | succ`);
                                    the judge accepts codomains written differently that form the
                                    same types, and rejects the constant `Tree`
* `bool_frame_holds`, `nat_frame_holds`   a dependent `Bool` claim and `Π n. Eq n n` (with
                                    `idL`) proved through the judged frame

Not proved here. Forming fails on any call (a motive that calls a function
hypothesis), on `Stuck`, and on running out of fuel or depth; a formed type
that is a symbol is kept as it is, not split as `formSearch` splits it. The
judge compares formed types as values: two programs that form types equal on
every member but different as symbolic values (say, after different splits)
may be rejected. Forming at a neutral that already carries frames is not
modelled: the hypothesis is a symbol, and a frame on a neutral with frames
would need the motive run on a call answer, which the symbolic machine does
not inspect. The arms are judged as in `FormWalk2`: `armsCheck` decides `Bool`
arms, and the `Nat` step arm is judged totally by a `Prop` (`StepOK`), proved
by hand in `nat_frame_holds`. The eliminators are `FormWalk2`'s models
(`boolElimT`, `natElimT`), not disp's compiled ones, and the judge is this
model's, not read from disp's `respond_face`. `judgeFrame_sound` concludes about
the eliminator program (`elimProg`), which ignores the head's arity; that the
walker pushes the frame needs, in addition, the arms' number to be the head's
arity and that arity positive, as `elimFrame_formed_sound` asks (a head of arity
`0` with judged arms pushes no frame from them).
-/
import TreeCalculus.FormWalk2

namespace TreeCalculus
namespace Tree
namespace FormWalk3
open SymM Expr FormWalk FormWalk2

/-! ## Forming a type symbolically, branch by branch -/

/-- All of the lists, or nothing. -/
def collect {α : Type} : List (Option (List α)) → Option (List α)
  | [] => some []
  | o :: os =>
    match o, collect os with
    | some l, some l' => some (l ++ l')
    | _, _ => none

theorem collect_mem {α : Type} : ∀ {os : List (Option (List α))} {L : List α},
    collect os = some L → ∀ o ∈ os, ∃ l, o = some l ∧ ∀ a ∈ l, a ∈ L
  | [], _, _, _, h => absurd h List.not_mem_nil
  | o :: os, L, h, o', ho' => by
    simp only [collect] at h
    rcases e1 : o with _ | l <;> rcases e2 : collect os with _ | l' <;> simp [e1, e2] at h
    subst h
    rcases List.mem_cons.1 ho' with rfl | hm
    · exact ⟨l, e1, fun a ha => List.mem_append_left _ ha⟩
    · obtain ⟨l2, e, hl⟩ := collect_mem e2 o' hm
      exact ⟨l2, e, fun a ha => List.mem_append_right _ (hl a ha)⟩

/-- **Forming a type symbolically**: phase 1 of `FormWalk2`'s former, keeping
the formed values. Run from `m`, tracking the input `inp`; at `Need` split the
symbol (names fresh for the state and the input) and form on each branch; at
`Done T` keep `T` with the branch's input. Any call, `Stuck`, or fuel or depth
leaf makes the whole forming fail. -/
def formTys (fuel : Nat) : Nat → SMachine → Val → Option (List (Val × Val))
  | 0, _, _ => none
  | d + 1, m, inp =>
    match smRun fuel m with
    | ⟨.live (.done T), _, calls⟩ => if calls.isEmpty then some [(T, inp)] else none
    | ⟨.need s m', _, calls⟩ =>
      if calls.isEmpty then
        match s.1.alts (freshFor m' inp) with
        | some alts => collect (alts.map fun alt => formTys fuel d (substM s alt m') (substV s alt inp))
        | none => none
      else none
    | _ => none

/-- **Forming is sound and covers every filling.** If forming from `m` with
input `inp` (without neutrals) gives the branches `L`, then at every typed
filling `σ`, some formed `(T, h)` in `L` and some typed branch filling `σ'`
give `h` the instance of `inp`, and the instance of `m` finishes with the
instance of `T`. -/
theorem formTys_sound {fuel : Nat} : ∀ (d : Nat) (m : SMachine) (inp : Val) (L : List (Val × Val)),
    formTys fuel d m inp = some L → inp.nbs = [] →
    ∀ σ φ, SymM.Typed σ → Answered σ φ m →
    ∃ T h σ', (T, h) ∈ L ∧ SymM.Typed σ' ∧ inst σ' φ h = inst σ φ inp ∧
      ∃ N, mSettle (mAdvance (instM σ φ m) N) = .done (inst σ' φ T)
  | 0, _, _, _, h => by simp [formTys] at h
  | d + 1, m, inp, L, h => by
    intro hinp σ φ hσ hAm
    have hsim := smRun_sim fuel m
    have hcov := smRun_cover fuel m
    simp only [formTys] at h
    split at h
    · rename_i T0 k calls e
      rw [e] at hsim hcov
      split at h
      · rename_i hc
        have hc0 : calls = [] := by simpa using hc
        subst hc0
        simp only [Option.some.injEq] at h
        subst h
        have hR := (hsim σ φ).1 (answers_nil σ φ)
        exact ⟨T0, inp, σ, List.mem_singleton_self _, hσ, rfl, _, hR.1⟩
      · cases h
    · rename_i s m' k calls e
      rw [e] at hsim hcov
      split at h
      · rename_i hc
        have hc0 : calls = [] := by simpa using hc
        subst hc0
        split at h
        · rename_i alts ht
          have hR := (hsim σ φ).1 (answers_nil σ φ)
          have hAm' : Answered σ φ m' := answered_cover hcov hAm (answers_nil σ φ)
          obtain ⟨alt, ha, σ', hσ', hA', hm', hi', hn'⟩ := branch_inst hσ ht hAm' hinp
          obtain ⟨l, hl, hlL⟩ := collect_mem h _ (List.mem_map_of_mem ha)
          obtain ⟨T, hh, σ'', hmem, hσ'', hi'', N, hN⟩ := formTys_sound d _ _ l hl hn' σ' φ hσ' hA'
          refine ⟨T, hh, σ'', hlL _ hmem, hσ'', by rw [hi'', hi'], k + charges σ φ [] + N, ?_⟩
          rw [hm'] at hN
          rw [mAdvance_add, mAdvance_congr hR.1]
          exact hN
        · cases h
      · cases h
    · cases h

/-! ## The type of an `Elim` frame, formed at the hypothesis -/

/-- The filling of the hypothesis `(c, k)` by `t`, defaults elsewhere. -/
def hypFill (c : Code) (k : Nat) (t : Tree) : Code → Nat → Tree := upd (fun c' _ => c'.dflt) (c, k) t

theorem typed_hypFill {c : Code} {k : Nat} {t : Tree} (ht : c.Mem t) : SymM.Typed (hypFill c k t) :=
  typed_upd (fun c _ => Code.mem_dflt c) ht

theorem inst_hyp (c : Code) (k : Nat) (t : Tree) (φ : Tree → Tree → Tree × Nat) :
    inst (hypFill c k t) φ (.sym c k) = t := by
  simp [inst, hypFill, upd]

theorem instM_hyp (B : Tree) (c : Code) (k : Nat) (t : Tree) (φ : Tree → Tree → Tree × Nat) :
    instM (hypFill c k t) φ (.run (.known B) (.sym c k) []) = mStart B t := by
  simp [instM, inst, instSt, mStart, hypFill, upd]

theorem answered_hyp (σ φ) (B : Tree) (c : Code) (k : Nat) :
    Answered σ φ (.run (.known B) (.sym c k) []) := by
  intro p hp
  simp [SMachine.nbs, SMachine.vals, stVals, Val.nbs] at hp

/-- A program `B` run on a member `n`, with the machine's start finishing with
`R`, evaluates to `R`. -/
theorem eval_of_start {B n R : Tree} {N : Nat} (h : mSettle (mAdvance (mStart B n) N) = .done R) :
    ∃ k, EvalDisp B n R k := by
  obtain ⟨r, k, hE, _, e⟩ := reach_back N B n [] R h
  simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at e
  subst e
  exact ⟨k, hE⟩

/-- **Forming from a hypothesis covers every member**: if forming `B` on the
symbol `(c, k)` gives `L`, every member `n` of `c` is the instance of the input
of some formed `(T, h)` in `L`, under a typed branch filling `σ'`, and `B n`
evaluates to the instance of `T`. -/
theorem formTys_hyp {fuel d : Nat} {B : Tree} {c : Code} {k : Nat} {L : List (Val × Val)}
    (hF : formTys fuel d (.run (.known B) (.sym c k) []) (.sym c k) = some L) :
    ∀ n, c.Mem n → ∃ T h σ', (T, h) ∈ L ∧ SymM.Typed σ' ∧ inst σ' dispAns h = n ∧
      ∃ j, EvalDisp B n (inst σ' dispAns T) j := by
  intro n hn
  obtain ⟨T, h, σ', hm, hσ', hi, N, hN⟩ := formTys_sound d _ _ L hF rfl (hypFill c k n) dispAns
    (typed_hypFill hn) (answered_hyp _ _ B c k)
  rw [instM_hyp] at hN
  rw [inst_hyp] at hi
  exact ⟨T, h, σ', hm, hσ', hi, eval_of_start hN⟩

/-- **The type of an `Elim` frame, formed symbolically**: the motive run on the
hypothesis symbol, split where the motive needs it. -/
def frameTys (fuel d : Nat) (E : EHead) (k : Nat) : Option (List (Val × Val)) :=
  formTys fuel d (.run (.known E.motive) (.sym E.ind k) []) (.sym E.ind k)

/-- **The `Elim` frame against its formed type.** The walker pushes
`Elim (E, arms)` on the hypothesis `(E.ind, k)` (`walker_push`). If the motive's
type at the hypothesis is formed symbolically (`frameTys`, giving `L`) and the
arms are judged at the gate's types, then at every member `n` filling the
hypothesis, some formed type `T` of `L`, on the branch `n` follows (its input
`h` instantiated to `n`), is the motive's type at `n` (`B n` evaluates to the
instance of `T`), and the frame's instance there is a member of it
(`elimFrame_sound`). -/
theorem elimFrame_formed_sound {fuel d : Nat} (E : EHead) (k : Nat) (arms : List Tree)
    (hlen : arms.length = E.arity) (hpos : 0 < E.arity) (hA : ArmsOK E.ind E.motive arms)
    {L : List (Val × Val)} (hF : frameTys fuel d E k = some L) :
    wFeed (wElim (.head E) (.neu ⟨E.ind, k, []⟩)) arms =
      some (.neu ⟨E.ind, k, [.elim E arms]⟩) ∧
    ∀ n, E.ind.Mem n → ∃ T h σ', (T, h) ∈ L ∧ SymM.Typed σ' ∧ inst σ' dispAns h = n ∧
      (∃ j, EvalDisp E.motive n (inst σ' dispAns T) j) ∧
      ∀ r, FramesInst [.elim E arms] n r → TyMem (inst σ' dispAns T) r := by
  obtain ⟨hpush, hsound⟩ := elimFrame_sound E k arms hlen hpos hA
  refine ⟨hpush, fun n hn => ?_⟩
  obtain ⟨T, h, σ', hm, hσ', hi, j, hj⟩ := formTys_hyp hF n hn
  exact ⟨T, h, σ', hm, hσ', hi, ⟨j, hj⟩, fun r hr => hsound n hn r hr _ j hj⟩

/-! ## Judging the frame against a claim's codomain -/

/-- A formed pair whose two types coincide as values. -/
def sameTy : Val → Bool
  | .hfork a b => a == b
  | .known (.fork a b) => a == b
  | _ => false

/-- **The judge of an `Elim` frame against a claim `Π h. C h`**: form the
motive's type and the codomain together, by `pairT E.motive C` on the
hypothesis symbol, and accept when on every branch the two formed types are the
same value. The arms are judged separately (`ArmsOK`). -/
def judgeFrame (fuel d : Nat) (E : EHead) (C : Tree) : Bool :=
  match formTys fuel d (.run (.known (FormWalk.pairT E.motive C)) (.sym E.ind 0) []) (.sym E.ind 0) with
  | some L => L.all fun p => sameTy p.1
  | none => false

theorem sameTy_inst {σ φ} {v : Val} (h : sameTy v = true) : ∃ a, inst σ φ v = .fork a a := by
  match v, h with
  | .hfork a b, h =>
    simp only [sameTy, beq_iff_eq] at h
    subst h
    exact ⟨_, rfl⟩
  | .known (.fork a b), h =>
    simp only [sameTy, beq_iff_eq] at h
    subst h
    exact ⟨_, rfl⟩

/-- **Judging the frame against the formed type is sound.** If the judge
accepts the frame for the codomain `C` and the arms are judged at the gate's
types, the eliminator with its arms inhabits `Π h. C h`, totally: on every
member `n`, `C n` and the eliminator both finish, and the eliminator's answer is
a member of the type `C n`. -/
theorem judgeFrame_sound {fuel d : Nat} {E : EHead} {C : Tree} {arms : List Tree}
    (hJ : judgeFrame fuel d E C = true) (hA : ArmsOK E.ind E.motive arms) :
    ∃ P, elimProg E.ind arms = some P ∧ PiHolds E.ind C P ∧
      ∀ n, E.ind.Mem n → ∃ T r k₁ k₂, EvalDisp C n T k₁ ∧ EvalDisp P n r k₂ ∧ TyMem T r := by
  unfold judgeFrame at hJ
  split at hJ
  · rename_i L hF
    obtain ⟨P, hP, hT⟩ := elim_total hA
    have key : ∀ n, E.ind.Mem n → ∃ T r k₁ k₂, EvalDisp C n T k₁ ∧ EvalDisp P n r k₂ ∧ TyMem T r := by
      intro n hn
      obtain ⟨T, h, σ', hm, _, _, j, hj⟩ := formTys_hyp hF n hn
      obtain ⟨a, ha⟩ := sameTy_inst (σ := σ') (φ := dispAns) ((List.all_eq_true.1 hJ) _ hm)
      rw [ha] at hj
      obtain ⟨TB, TC, hB, hC, e⟩ := FormWalk.pairT_inv hj.evalD
      simp only [Tree.fork.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨r, k₂, hr, T', k', hB', hmem⟩ := hT n hn
      obtain ⟨kB, hB⟩ := hB.disp
      obtain ⟨kC, hC⟩ := hC.disp
      rw [← (hB.det hB').1] at hmem
      exact ⟨_, r, kC, k₂, hC, hr, hmem⟩
    refine ⟨P, hP, fun n hn T v k₁ k₂ hC hv => ?_, key⟩
    obtain ⟨T', r, _, _, hC', hr, hm⟩ := key n hn
    rw [(hC.det hC').1, (hv.det hr).1]
    exact hm
  · cases hJ

/-! ## Examples: `Bool` and `Nat` -/

/-- An eliminator head for `Nat` with the motive `Π n. Eq n n`. -/
def natHead : EHead := ⟨.nat, eqSelf, 2⟩

/-- `boolMotive` written differently off the booleans: on a fork it answers
`False`, not `Tree`. -/
def boolMotive' : Tree :=
  .fork (.fork (eqTy trueT trueT) (.fork .leaf treeTy)) (.fork .leaf (.fork .leaf falseTy))

/-- `Π n. Eq n n` with the identity written as `Expr.lam` compiles it (`idL`),
not as `dispI`. -/
def eqSelfL : Tree := FormWalk.pairT idL idL

/-- **The frame's type, formed.** For `Bool`, the motive needs the hypothesis:
it is split, and the formed types are `Eq true true` at `true` and `Tree` at
`false`. For `Nat` and `Π n. Eq n n`, the formed type is `Eq h h` with the
hypothesis symbol `h` in it, with no split. The motive
`{n} => if (tree_eq n zero) { Tree } else { False }` splits the hypothesis into
`zero` and `succ n'`. At depth `1` the `Bool` forming fails (it needs a
split). -/
theorem frameTys_examples :
    frameTys 20 2 boolHead 0 =
      some [(.known (eqTy trueT trueT), .known trueT), (.known treeTy, .known falseT)] ∧
    frameTys 20 1 boolHead 0 = none ∧
    frameTys 50 1 natHead 0 = some [(.hfork (.sym .nat 0) (.sym .nat 0), .sym .nat 0)] ∧
    frameTys 50 2 ⟨.nat, zeroTreeFam, 2⟩ 0 =
      some [(.known treeTy, .known .leaf), (.known falseTy, .hfork (.known .leaf) (.sym .nat 1))] := by
  decide

/-- **The judge, on examples.** The `Bool` frame with motive `boolMotive` is
accepted for the codomain `boolMotive` and for `boolMotive'`, a different tree
that forms the same types on the booleans; the `Nat` frame with motive
`Π n. Eq n n` is accepted for `eqSelfL`, a different program forming `Eq h h`.
Both are rejected for the constant family `Tree`. -/
theorem judgeFrame_examples :
    judgeFrame 20 2 boolHead boolMotive = true ∧
    judgeFrame 20 2 boolHead boolMotive' = true ∧
    judgeFrame 50 1 natHead eqSelfL = true ∧
    judgeFrame 20 2 boolHead (.fork .leaf treeTy) = false ∧
    judgeFrame 50 2 natHead (.fork .leaf treeTy) = false := by
  decide

/-- **A dependent `Bool` claim through the judged frame**: `boolMotive'` is
inhabited by `Bool.elim` with the arms `refl` and `false`, the arms checked
(`armsCheck`) and the frame judged against the formed types. -/
theorem bool_frame_holds : PiHolds .bool boolMotive' (boolElimT reflT falseT) := by
  obtain ⟨P, hP, h, _⟩ := judgeFrame_sound (arms := [reflT, falseT]) judgeFrame_examples.2.1
    (armsCheck_sound (fuel := 10) (by decide) : ArmsOK .bool boolMotive [reflT, falseT])
  cases hP
  exact h

/-- **`Π n. Eq n n`, through the judged frame**: written with `idL`, the claim
is inhabited by `nat_rec` with the arms `refl` and `{_, _} => refl`, its frame
typed by the formed `Eq h h` (no split), the step arm judged totally. -/
theorem nat_frame_holds :
    PiHolds .nat eqSelfL (natElimT reflT (.fork .leaf (.fork .leaf reflT))) := by
  have hm : ∀ n, FormsMem eqSelf n reflT := fun n => by
    obtain ⟨k, h⟩ := (FormWalk.pairT_eval (dispI_eval n).evalD (dispI_eval n).evalD).disp
    exact ⟨_, _, h, by simp [TyMem, tyMemB, reflT]⟩
  obtain ⟨P, hP, h, _⟩ := judgeFrame_sound (E := natHead) (arms := [reflT, .fork .leaf (.fork .leaf reflT)])
    judgeFrame_examples.2.2.1 ⟨hm .leaf, fun k _ ih _ => ⟨_, reflT, 1, 1, .k _ _, .k _ _, hm _⟩⟩
  cases hP
  exact h

end FormWalk3
end Tree
end TreeCalculus

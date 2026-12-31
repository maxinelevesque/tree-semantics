/-
# One compiled program for all runtime loop bounds

The table has one recursive controller entry. Its fuel, initial public state
and opponent are input data, independent of compilation. Every iteration
normalizes the computed budget, executes and decodes a real bounded probe,
computes the public view and new state, and retains its exact receiver event.
The final-self wrapper supplies the literal compiled controller to probes.

The exact recurrence counts EvalC rules, including all state operations,
normalization, simulator/decoder work, dispatch, history and output. Input
trees are supplied values; expanded serialization and heap metrics are
separate. No endpoint theorem is assumed in a controller structure.

Not proved here. Heap allocation/peak bounds, malformed-fuel rejection as a
separate public protocol, item6 composition, reciprocal formation and actual
imported external communication instances are outside these execution theorems.
-/
import TreeCalculus.GatAdaptiveLoop15Data

namespace TreeCalculus
namespace Gat

def r15LoopPack (fuel : Nat) (s history A Y : Tree) : Tree :=
  .fork s (.fork (Tree.num fuel) (.fork history (.fork A Y)))

def r15LoopPackFO (s fuel history A Y : Tree.FO) : Tree.FO :=
  .fork s (.fork fuel (.fork history (.fork A Y)))

def r15LoopHistFO (b o h : Nat) : Tree.FO :=
  .fork (.fork (.var b) (.var o)) (.var h)

def r15LoopFinishFO (p : r15LoopSpec) (s : Nat) (history : Tree.FO) : Tree.FO :=
  .fork (.var s) (.fork (r15LoopDataFO p.output (r15LoopOne s)) history)

def r15LoopAfterNextFO (p : r15LoopSpec) : Tree.FO :=
  .case (r15LoopDataFO p.halt (r15LoopTwo 1 12))
    (.call 7 (r15LoopPackFO (.var 0) (.var 4) (r15LoopHistFO 3 1 8) (.var 6) (.var 5)))
    (r15LoopFinishFO p 1 (r15LoopHistFO 4 2 9))
    (r15LoopFinishFO p 2 (r15LoopHistFO 5 3 10))

def r15LoopAfterViewFO (p : r15LoopSpec) : Tree.FO :=
  .case (.stem (r15LoopDataFO p.next (r15LoopTwo 0 11))) .leaf
    (r15LoopAfterNextFO p) .leaf

def r15LoopAfterObsFO (p : r15LoopSpec) : Tree.FO :=
  .case (.stem (r15LoopDataFO p.view (r15LoopOne 0))) .leaf
    (r15LoopAfterViewFO p) .leaf

def r15LoopAfterBudgetFO (p : r15LoopSpec) : Tree.FO :=
  .case (.stem (.call 5 (.fork (.var 0)
    (.call 1 (.fork (.var 0) (.fork (.var 2) (.var 3))))))) .leaf
    (r15LoopAfterObsFO p) .leaf

def r15LoopStepFO (p : r15LoopSpec) : Tree.FO :=
  .case (.stem (.call 6 (r15LoopDataFO p.budget (r15LoopOne 8)))) .leaf
    (r15LoopAfterBudgetFO p) .leaf

/-- Function 7 contains one recursive call, guarded by a runtime unary stem. -/
def r15LoopLoopFO (p : r15LoopSpec) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 0) .leaf .leaf
          (.case (.var 5) (r15LoopFinishFO p 7 (.var 3)) (r15LoopStepFO p) .leaf))))

/-- Public input is fork opponent (fork runtimeFuel initialState). -/
def r15LoopInput (Y : Tree) (fuel : Nat) (s : Tree) : Tree :=
  .fork Y (.fork (Tree.num fuel) s)

/-- Function 8 unwraps public input and constructs the same final self code. -/
def r15LoopMainFO (p : r15LoopSpec) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.call 7 (r15LoopPackFO (.var 0) (.var 1) .leaf
          (gac14SelfFO (.var 4)) (.var 3)))))

def r15LoopProg (p : r15LoopSpec) : List Tree.FO :=
  gac14ObsProg ++ [r15LoopNormF, r15LoopLoopFO p, r15LoopMainFO p]

def r15LoopEntry (p : r15LoopSpec) : Tree := Tree.fxEntry (r15LoopProg p) 8

def r15LoopCompile (p : r15LoopSpec) : Tree := gfbSelf (gac14W (r15LoopEntry p))

def r15LoopRawCompile (p : r15LoopRawSpec) : Option Tree :=
  (r15LoopParse p).map r15LoopCompile

/-- Environment after the four checked pair destructors of function 7. -/
def r15LoopEnv (fuel : Nat) (s history A Y : Tree) : List Tree :=
  [Y, A, .fork A Y, history, .fork history (.fork A Y), Tree.num fuel,
    .fork (Tree.num fuel) (.fork history (.fork A Y)), s, r15LoopPack fuel s history A Y]

def r15LoopCommonW (p : r15LoopSpec) (Y A s : Tree) : Nat :=
  let d := gac14DataEval p.budget (r15LoopStore s)
  let b := r15LoopBudget p s
  let raw := gac14ObsCode (gac14Observe b Y A)
  let o := r15LoopReceive p Y A b
  3231 + r15LoopDataW p.budget (r15LoopOne 8) (r15LoopStore s) + r15LoopNormW d +
    r15LoopSimW b Y A + gac14DecodeW b (gac14Observe b Y A) +
    r15LoopDataW p.view (r15LoopOne 0) (r15LoopStore raw) +
    r15LoopDataW p.next (r15LoopTwo 0 11) (r15LoopPairStore o s)

/-- Exact cost of the compiled inner loop; no whole-run execution is selected
by this definition. The probe term is computed by the bounded meter. -/
def r15LoopW (p : r15LoopSpec) (Y A : Tree) : Nat → Tree → Nat
  | 0, s => r15LoopDataW p.output (r15LoopOne 7) (r15LoopStore s) + 2089
  | fuel+1, s =>
    let o := r15LoopReceive p Y A (r15LoopBudget p s)
    let next := r15LoopNext p o s
    r15LoopCommonW p Y A s +
      r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s) +
      match r15LoopHalt p o s with
      | .leaf => 795 + r15LoopW p Y A fuel next
      | .stem _ => 490 + r15LoopDataW p.output (r15LoopOne 1) (r15LoopStore next)
      | .fork _ _ => 841 + r15LoopDataW p.output (r15LoopOne 2) (r15LoopStore next)

theorem r15LoopHist_run (P : List Tree.FO) (env : List Tree) (i j k : Nat)
    (b : Nat) (o history : Tree) (hb : env[i]? = some (Tree.num b))
    (ho : env[j]? = some o) (hh : env[k]? = some history) :
    ∃ n, Tree.gcRunC P env (r15LoopHistFO i j k)
      (.fork (.fork (Tree.num b) o) history) n (14*(i+j+k)+85) :=
  garMk (.fork (.fork (.var hb) (.var ho)) (.var hh)) (by omega)

theorem r15LoopFinish_run (P : List Tree.FO) (env : List Tree) (p : r15LoopSpec)
    (i : Nat) (s history : Tree) (hs : env[i]? = some s)
    {h : Tree.FO} {kh NH : Nat} (hh : Tree.gcRunC P env h history kh NH) :
    ∃ k, Tree.gcRunC P env (r15LoopFinishFO p i h)
      (.fork s (.fork (r15LoopOutput p s) history)) k
      (14*i+17 + r15LoopDataW p.output (r15LoopOne i) (r15LoopStore s) + NH + 34) := by
  obtain ⟨ko,ho⟩ := r15LoopData_one P env p.output i s hs
  exact garMk (.fork (.var hs) (.fork ho hh)) (by omega)

/-- All computation before the halt test composes with any actual continuation
run. The continuation is an ordinary derivation, not a field of the policy. -/
theorem r15LoopStep_run (p : r15LoopSpec) (Y A : Tree) (fuel : Nat) (s : Tree)
    (history : List r15LoopEvent) {r : Tree} {kt NT : Nat}
    (ht : Tree.gcRunC (r15LoopProg p)
      (r15LoopNext p (r15LoopReceive p Y A (r15LoopBudget p s)) s ::
       r15LoopReceive p Y A (r15LoopBudget p s) ::
       gac14ObsCode (gac14Observe (r15LoopBudget p s) Y A) ::
       Tree.num (r15LoopBudget p s) :: Tree.num fuel ::
       r15LoopEnv (fuel+1) s (r15LoopHistory history) A Y)
      (r15LoopAfterNextFO p) r kt NT) :
    ∃ k, Tree.gcRunC (r15LoopProg p)
      [r15LoopPack (fuel+1) s (r15LoopHistory history) A Y]
      (r15LoopLoopFO p) r k (r15LoopCommonW p Y A s + NT) := by
  let P := r15LoopProg p
  let E := r15LoopEnv (fuel+1) s (r15LoopHistory history) A Y
  let b := r15LoopBudget p s
  let raw := gac14ObsCode (gac14Observe b Y A)
  let o := r15LoopReceive p Y A b
  obtain ⟨kb,hb⟩ := r15LoopData_one P (Tree.num fuel :: E) p.budget 8 s rfl
  obtain ⟨kn,hn⟩ := r15LoopNorm_run P rfl (gac14DataEval p.budget (r15LoopStore s))
  obtain ⟨ks,hs,hsu⟩ := r15LoopSim_run b Y A
  obtain ⟨kd,hd⟩ := r15LoopDecode_run b Y A
  have hs' := gac14Run_append hs [r15LoopNormF,r15LoopLoopFO p,r15LoopMainFO p]
  have hd' := gac14Run_append hd [r15LoopNormF,r15LoopLoopFO p,r15LoopMainFO p]
  obtain ⟨kv,hv⟩ := r15LoopData_one P
    (raw :: Tree.num b :: Tree.num fuel :: E) p.view 0 raw rfl
  obtain ⟨ku,hu⟩ := r15LoopData_two P
    (o :: raw :: Tree.num b :: Tree.num fuel :: E) p.next 0 11 o s rfl rfl
  have hsc : Tree.gcRunC P (Tree.num b :: Tree.num fuel :: E)
      (.call 1 (.fork (.var 0) (.fork (.var 2) (.var 3))))
      (gac14RawCode b (gac14Observe b Y A)) _ _ := Tree.gcRunC.call
    (Tree.gcRunC.fork (Tree.gcRunC.var (i := 0) rfl)
      (Tree.gcRunC.fork (Tree.gcRunC.var (i := 2) rfl) (Tree.gcRunC.var (i := 3) rfl)))
    (show P[1]? = some garSimF from rfl) hs'
  have hdc : Tree.gcRunC P (Tree.num b :: Tree.num fuel :: E)
      (.call 5 (.fork (.var 0) (.call 1 (.fork (.var 0) (.fork (.var 2) (.var 3))))))
      (gac14ObsCode (gac14Observe b Y A)) _ _ := Tree.gcRunC.call
    (Tree.gcRunC.fork (Tree.gcRunC.var (i := 0) rfl) hsc)
    (show P[5]? = some gac14DecodeF from rfl) hd'
  have hbc := Tree.gcRunC.call hb (show P[6]? = some r15LoopNormF from rfl) hn
  exact garMk
    (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
        (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
          (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
            (Tree.gcRunC.caseStem (Tree.gcRunC.var rfl)
              (Tree.gcRunC.caseStem (Tree.gcRunC.stem hbc)
                (Tree.gcRunC.caseStem (Tree.gcRunC.stem hdc)
                  (Tree.gcRunC.caseStem (Tree.gcRunC.stem hv)
                    (Tree.gcRunC.caseStem (Tree.gcRunC.stem hu) ht)))))))))
    (by simp only [r15LoopCommonW, b, raw, o] <;> omega)

theorem r15LoopLoop_run (p : r15LoopSpec) (Y A : Tree) : ∀ fuel s history,
    ∃ k, Tree.gcRunC (r15LoopProg p)
      [r15LoopPack fuel s (r15LoopHistory history) A Y] (r15LoopLoopFO p)
      (r15LoopAnswerCode (r15LoopRun p (r15LoopReceive p Y A) fuel s history)) k
      (r15LoopW p Y A fuel s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s history
    obtain ⟨ko,ho⟩ := r15LoopFinish_run (r15LoopProg p)
      (r15LoopEnv 0 s (r15LoopHistory history) A Y) p 7 s (r15LoopHistory history)
      rfl (Tree.gcRunC.var (i := 3) rfl)
    exact garMk
      (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
        (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
          (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
            (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
              (Tree.gcRunC.caseLeaf (Tree.gcRunC.var rfl) ho)))))
      (by simp only [r15LoopW] <;> omega)
  | succ fuel ih =>
    intro s history
    let P := r15LoopProg p
    let b := r15LoopBudget p s
    let o := r15LoopReceive p Y A b
    let next := r15LoopNext p o s
    let history' := r15LoopEvent.mk b o :: history
    let E := next :: o :: gac14ObsCode (gac14Observe b Y A) :: Tree.num b ::
      Tree.num fuel :: r15LoopEnv (fuel+1) s (r15LoopHistory history) A Y
    obtain ⟨kh,hh⟩ := r15LoopData_two P E p.halt 1 12 o s rfl rfl
    change Tree.gcRunC P E (r15LoopDataFO p.halt (r15LoopTwo 1 12))
      (r15LoopHalt p (r15LoopReceive p Y A (r15LoopBudget p s)) s) kh
      (r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s)) at hh
    cases he : r15LoopHalt p (r15LoopReceive p Y A (r15LoopBudget p s)) s with
    | leaf =>
      obtain ⟨kr,hr⟩ := ih next history'
      obtain ⟨kl,hl⟩ := r15LoopHist_run P E 3 1 8 b o (r15LoopHistory history) rfl rfl rfl
      have hc : Tree.gcRunC P E
          (.call 7 (r15LoopPackFO (.var 0) (.var 4) (r15LoopHistFO 3 1 8) (.var 6) (.var 5)))
          (r15LoopAnswerCode (r15LoopRun p (r15LoopReceive p Y A) fuel next history')) _ _ :=
        Tree.gcRunC.call
        (Tree.gcRunC.fork (Tree.gcRunC.var (i := 0) rfl)
          (Tree.gcRunC.fork (Tree.gcRunC.var (i := 4) rfl)
            (Tree.gcRunC.fork hl
              (Tree.gcRunC.fork (Tree.gcRunC.var (i := 6) rfl)
                (Tree.gcRunC.var (i := 5) rfl)))))
        (show P[7]? = some (r15LoopLoopFO p) from rfl) hr
      have hh' : Tree.gcRunC P E (r15LoopDataFO p.halt (r15LoopTwo 1 12)) .leaf kh
          (r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s)) := by
        simpa only [he] using hh
      obtain ⟨k,h⟩ := r15LoopStep_run p Y A fuel s history (Tree.gcRunC.caseLeaf hh' hc)
      exact garMk (by simpa only [r15LoopRun, he, next, history', o, b] using h)
        (by
          simp only [r15LoopW, he]
          change r15LoopCommonW p Y A s +
              (r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s) +
                (599 + r15LoopW p Y A fuel next + 7 + 163) + 26) =
            r15LoopCommonW p Y A s +
              r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s) +
                (795 + r15LoopW p Y A fuel next)
          omega)
    | stem a =>
      obtain ⟨kl,hl⟩ := r15LoopHist_run P (a::E) 4 2 9 b o (r15LoopHistory history) rfl rfl rfl
      obtain ⟨kf,hf⟩ := r15LoopFinish_run P (a::E) p 1 next (r15LoopHistory history') rfl hl
      have hh' : Tree.gcRunC P E (r15LoopDataFO p.halt (r15LoopTwo 1 12)) (.stem a) kh
          (r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s)) := by
        simpa only [he] using hh
      obtain ⟨k,h⟩ := r15LoopStep_run p Y A fuel s history (Tree.gcRunC.caseStem hh' hf)
      exact garMk
        (by simpa only [r15LoopRun, he, r15LoopAnswerCode, r15LoopFinish,
          next, history', o, b] using h)
        (by
          simp only [r15LoopW, he]
          change r15LoopCommonW p Y A s +
              (r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s) +
                (31 + r15LoopDataW p.output (r15LoopOne 1) (r15LoopStore next) +
                  295 + 34) + 130) =
            r15LoopCommonW p Y A s +
              r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s) +
                (490 + r15LoopDataW p.output (r15LoopOne 1) (r15LoopStore next))
          omega)
    | fork a c =>
      obtain ⟨kl,hl⟩ := r15LoopHist_run P (c::a::E) 5 3 10 b o (r15LoopHistory history) rfl rfl rfl
      obtain ⟨kf,hf⟩ := r15LoopFinish_run P (c::a::E) p 2 next (r15LoopHistory history') rfl hl
      have hh' : Tree.gcRunC P E (r15LoopDataFO p.halt (r15LoopTwo 1 12)) (.fork a c) kh
          (r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s)) := by
        simpa only [he] using hh
      obtain ⟨k,h⟩ := r15LoopStep_run p Y A fuel s history (Tree.gcRunC.caseFork hh' hf)
      exact garMk
        (by simpa only [r15LoopRun, he, r15LoopAnswerCode, r15LoopFinish,
          next, history', o, b] using h)
        (by
          simp only [r15LoopW, he]
          change r15LoopCommonW p Y A s +
              (r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s) +
                (45 + r15LoopDataW p.output (r15LoopOne 2) (r15LoopStore next) +
                  337 + 34) + 425) =
            r15LoopCommonW p Y A s +
              r15LoopDataW p.halt (r15LoopTwo 1 12) (r15LoopPairStore o s) +
                (841 + r15LoopDataW p.output (r15LoopOne 2) (r15LoopStore next))
          omega)

theorem r15LoopMain_run (p : r15LoopSpec) (Y : Tree) (fuel : Nat) (s : Tree) :
    ∃ k, Tree.gcRunC (r15LoopProg p)
      [.fork (r15LoopInput Y fuel s) (gac14W (r15LoopEntry p))]
      (r15LoopMainFO p)
      (r15LoopAnswerCode (r15LoopSource p Y (r15LoopCompile p) fuel s)) k
      (r15LoopW p Y (r15LoopCompile p) fuel s + 1876) := by
  obtain ⟨kl,hl⟩ := r15LoopLoop_run p Y (r15LoopCompile p) fuel s []
  obtain ⟨ks,hs⟩ := garMk
    (P := r15LoopProg p)
    (env := [s,Tree.num fuel,.fork (Tree.num fuel) s,Y,gac14W (r15LoopEntry p),
      r15LoopInput Y fuel s,.fork (r15LoopInput Y fuel s) (gac14W (r15LoopEntry p))])
    (e := gac14SelfFO (.var 4)) (r := r15LoopCompile p)
    (Tree.gcRunC.fork (Tree.gcRunC.stem (Tree.gcRunC.var (i := 4) rfl))
      (Tree.gcRunC.fork Tree.gcRunC.leaf (Tree.gcRunC.var (i := 4) rfl)))
    (show 190 = 190 from rfl)
  exact garMk
    (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
        (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
          (Tree.gcRunC.call
            (Tree.gcRunC.fork (Tree.gcRunC.var (i := 0) rfl)
              (Tree.gcRunC.fork (Tree.gcRunC.var (i := 1) rfl)
                (Tree.gcRunC.fork Tree.gcRunC.leaf
                  (Tree.gcRunC.fork hs (Tree.gcRunC.var (i := 3) rfl)))))
            (show (r15LoopProg p)[7]? = some (r15LoopLoopFO p) from rfl) hl))))
    (by omega)

/-- Exact forward adequacy for every runtime bound and initial state. -/
theorem r15LoopForward (p : r15LoopSpec) (Y : Tree) (fuel : Nat) (s : Tree) :
    Tree.EvalC (r15LoopCompile p) (r15LoopInput Y fuel s)
      (r15LoopAnswerCode (r15LoopSource p Y (r15LoopCompile p) fuel s))
      (r15LoopW p Y (r15LoopCompile p) fuel s + 1942) := by
  obtain ⟨k,h⟩ := r15LoopMain_run p Y fuel s
  have he := gcEntry_sim (f := 8) (body := r15LoopMainFO p) rfl h
  exact (gac14Engine_run he).cast (by omega)

/-- Every actual run has exactly the source result, receiver history and cost.
Totality of the source and deterministic EvalC establish reverse adequacy. -/
theorem r15LoopReverse {p : r15LoopSpec} {Y s r : Tree} {fuel n : Nat}
    (h : Tree.EvalC (r15LoopCompile p) (r15LoopInput Y fuel s) r n) :
    r = r15LoopAnswerCode (r15LoopSource p Y (r15LoopCompile p) fuel s) ∧
      n = r15LoopW p Y (r15LoopCompile p) fuel s + 1942 :=
  Tree.EvalC.det h (r15LoopForward p Y fuel s)

theorem r15LoopExact (p : r15LoopSpec) (Y s r : Tree) (fuel n : Nat) :
    Tree.EvalC (r15LoopCompile p) (r15LoopInput Y fuel s) r n ↔
      r = r15LoopAnswerCode (r15LoopSource p Y (r15LoopCompile p) fuel s) ∧
      n = r15LoopW p Y (r15LoopCompile p) fuel s + 1942 := by
  constructor
  · exact r15LoopReverse
  · rintro ⟨rfl,rfl⟩
    exact r15LoopForward p Y fuel s

theorem r15LoopAnswer_exact (p : r15LoopSpec) (Y s : Tree)
    (fuel : Nat) (a : r15LoopAnswer) :
    Tree.Eval (r15LoopCompile p) (r15LoopInput Y fuel s) (r15LoopAnswerCode a) ↔
      a = r15LoopSource p Y (r15LoopCompile p) fuel s := by
  constructor
  · intro h
    apply r15LoopAnswerCode_injective
    exact Tree.Eval.det h (r15LoopForward p Y fuel s).eval
  · rintro rfl
    exact (r15LoopForward p Y fuel s).eval

theorem r15LoopTotal (p : r15LoopSpec) (Y s : Tree) (fuel : Nat) :
    ∃ r n, Tree.EvalC (r15LoopCompile p) (r15LoopInput Y fuel s) r n :=
  ⟨_,_,r15LoopForward p Y fuel s⟩

/-- The compiled program has the same result, including its exact receiver
history, whenever its receiver interfaces agree. Rule counts may differ:
internal simulator work is explicitly not an accessible policy channel. -/
theorem r15LoopCompiled_accessible (p : r15LoopSpec) (Y Z s : Tree) (fuel : Nat)
    (hv : ∀ b, r15LoopReceive p Y (r15LoopCompile p) b =
      r15LoopReceive p Z (r15LoopCompile p) b)
    {r t : Tree} {n m : Nat}
    (hy : Tree.EvalC (r15LoopCompile p) (r15LoopInput Y fuel s) r n)
    (hz : Tree.EvalC (r15LoopCompile p) (r15LoopInput Z fuel s) t m) : r = t := by
  obtain ⟨hr,_⟩ := r15LoopReverse hy
  obtain ⟨ht,_⟩ := r15LoopReverse hz
  have he := r15LoopRun_accessible p hv fuel s []
  exact hr.trans ((congrArg r15LoopAnswerCode he).trans ht.symm)

theorem r15LoopRawForward {raw : r15LoopRawSpec} {p : r15LoopSpec}
    (hp : r15LoopParse raw = some p) (Y s : Tree) (fuel : Nat) :
    r15LoopRawCompile raw = some (r15LoopCompile p) ∧
    Tree.EvalC (r15LoopCompile p) (r15LoopInput Y fuel s)
      (r15LoopAnswerCode (r15LoopSource p Y (r15LoopCompile p) fuel s))
      (r15LoopW p Y (r15LoopCompile p) fuel s + 1942) :=
  ⟨by simp [r15LoopRawCompile, hp], r15LoopForward p Y fuel s⟩

end Gat
end TreeCalculus

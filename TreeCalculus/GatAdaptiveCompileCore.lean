/-
# First-order compilation of finite adaptive control

**`gac14Ctl_run`** gives an actual counted first-order run for every source
trace, with source charge at most its weight and weight at most the explicit
recurrence `gac14Upper`. Each probe uses the private pair Y,A unchanged;
only its decoded observation enters the controller store.

Not proved here. This is the inner compiler. The final self-reference
wrapper, reverse operational adequacy and dilemma corollary are separate.
-/
import TreeCalculus.GatAdaptiveCompileData

namespace TreeCalculus
namespace Gat

/-- Private suffix is [A,W,Y,input]. Controller data occupy the first n fields. -/
def gac14CtlFO : {n : Nat} → gac14Ctl n → Tree.FO
  | _, .ret d => gac14DataFO d
  | _, .save d p => .case (.stem (gac14DataFO d)) .leaf (gac14CtlFO p) .leaf
  | _, .split d z u f => .case (gac14DataFO d) (gac14CtlFO z) (gac14CtlFO u) (gac14CtlFO f)
  | n, .probe b p =>
    .case (.stem (.call 5 (.fork (gac14Lit (Tree.num b))
      (.call 1 (.fork (gac14Lit (Tree.num b)) (.fork (.var (n+2)) (.var n)))))))
      .leaf (gac14CtlFO p) .leaf

/-- All literal construction, variable access, calls and the observation binder. -/
def gac14ProbeOver (n b : Nat) : Nat := 2*gac14LitW (Tree.num b) + 28*n + 584

def gac14ProbeBound (b : Nat) : Option (Tree × Nat) → Nat
  | none => 4000*(b+1) + 486
  | some (_,j) => 4000*j + gac14SubW b (b-j) + 1192

/-- Explicit total upper recurrence from syntax, initial store and recorded
observations. It never selects an actual target runtime existentially. -/
def gac14Upper : {n : Nat} → gac14Ctl n → (Fin n → Tree) →
    List (Option (Tree × Nat)) → Nat
  | _, .ret d, s, _ => gac14DataW d s
  | _, .save d p, s, os => gac14DataW d s + 139 +
      gac14Upper p (gac14Push (gac14DataEval d s) s) os
  | _, .split d z u f, s, os =>
    match gac14DataEval d s with
    | .leaf => gac14DataW d s + gac14Upper z s os + 26
    | .stem a => gac14DataW d s + gac14Upper u (gac14Push a s) os + 130
    | .fork a b => gac14DataW d s + gac14Upper f (gac14Push b (gac14Push a s)) os + 425
  | n, .probe b p, s, os =>
    match os with
    | [] => gac14ProbeBound b none + gac14ProbeOver n b + gac14Upper p (gac14Push .leaf s) []
    | o::rest => gac14ProbeBound b o + gac14ProbeOver n b +
        gac14Upper p (gac14Push (gac14ObsCode o) s) rest

/-- Exact counted composition of simulation, decoding and continuation. -/
theorem gac14Probe_run {n : Nat} (Q : List Tree.FO) (A W Y input : Tree)
    (s : Fin n → Tree) (b : Nat) (next : gac14Ctl (n+1)) {raw obs r : Tree}
    {kS NS kD ND kR NR : Nat}
    (hs : Tree.gcRunC (gac14ObsProg++Q) [.fork (Tree.num b) (.fork Y A)] garSimF raw kS NS)
    (hd : Tree.gcRunC (gac14ObsProg++Q) [.fork (Tree.num b) raw] gac14DecodeF obs kD ND)
    (hr : Tree.gcRunC (gac14ObsProg++Q) (List.ofFn (gac14Push obs s) ++ [A,W,Y,input])
      (gac14CtlFO next) r kR NR) :
    ∃ k, Tree.gcRunC (gac14ObsProg++Q) (List.ofFn s ++ [A,W,Y,input])
      (gac14CtlFO (.probe b next)) r k (NS+ND+gac14ProbeOver n b+NR) := by
  have ha : (List.ofFn s ++ [A,W,Y,input])[n]? = some A := by
    rw [List.getElem?_append_right (by simp)]
    simp
  have hy : (List.ofFn s ++ [A,W,Y,input])[n+2]? = some Y := by
    rw [List.getElem?_append_right (by simp)]
    simp
  obtain ⟨kl,hl⟩ := gac14Lit_run (gac14ObsProg++Q) (List.ofFn s ++ [A,W,Y,input]) (Tree.num b)
  have hsc := Tree.gcRunC.call (.fork hl (.fork (.var hy) (.var ha)))
    (show (gac14ObsProg++Q)[1]? = some garSimF from rfl) hs
  have hdc := Tree.gcRunC.call (.fork hl hsc)
    (show (gac14ObsProg++Q)[5]? = some gac14DecodeF from rfl) hd
  simp only [gac14OfFn_push, List.cons_append] at hr
  exact garMk (Tree.gcRunC.caseStem (.stem hdc) hr)
    (by unfold gac14ProbeOver; omega)

/-- Actual weighted execution with additive probe charging and explicit upper. -/
theorem gac14Ctl_run (Q : List Tree.FO) (A W Y input : Tree)
    {n : Nat} {p : gac14Ctl n} {s : Fin n → Tree} {os : List (Option (Tree × Nat))}
    {r : Tree} {c : Nat} (h : gac14Exec A Y p s os r c) :
    ∃ k N, Tree.gcRunC (gac14ObsProg++Q) (List.ofFn s ++ [A,W,Y,input])
      (gac14CtlFO p) r k N ∧ c ≤ N ∧ N ≤ gac14Upper p s os := by
  induction h with
  | ret d s =>
    obtain ⟨k,hd⟩ := gac14Data_run (gac14ObsProg++Q) [A,W,Y,input] d s
    exact ⟨k,_,hd,by omega,Nat.le_refl _⟩
  | @save n d p s os r c h ih =>
    obtain ⟨k,N,hr,hl,hu⟩ := ih
    obtain ⟨kd,hd⟩ := gac14Data_run (gac14ObsProg++Q) [A,W,Y,input] d s
    simp only [gac14OfFn_push, List.cons_append] at hr
    refine ⟨_,_,.caseStem (.stem hd) hr,by omega,?_⟩
    simp only [gac14Upper]
    omega
  | @splitLeaf n d z u f s os r c he h ih =>
    obtain ⟨k,N,hr,hl,hu⟩ := ih
    obtain ⟨kd,hd⟩ := gac14Data_run (gac14ObsProg++Q) [A,W,Y,input] d s
    rw [he] at hd
    refine ⟨_,_,.caseLeaf hd hr,by omega,?_⟩
    simp only [gac14Upper,he]
    omega
  | @splitStem n d z u f s os a r c he h ih =>
    obtain ⟨k,N,hr,hl,hu⟩ := ih
    obtain ⟨kd,hd⟩ := gac14Data_run (gac14ObsProg++Q) [A,W,Y,input] d s
    rw [he] at hd
    simp only [gac14OfFn_push, List.cons_append] at hr
    refine ⟨_,_,.caseStem hd hr,by omega,?_⟩
    simp only [gac14Upper,he]
    omega
  | @splitFork n d z u f s os a b r c he h ih =>
    obtain ⟨k,N,hr,hl,hu⟩ := ih
    obtain ⟨kd,hd⟩ := gac14Data_run (gac14ObsProg++Q) [A,W,Y,input] d s
    rw [he] at hd
    simp only [gac14OfFn_push, List.cons_append] at hr
    refine ⟨_,_,.caseFork hd hr,by omega,?_⟩
    simp only [gac14Upper,he]
    omega
  | @hit n b j c p s v r os hv hj h ih =>
    obtain ⟨kR,NR,hr,hl,hu⟩ := ih
    obtain ⟨kS,NS,hs,hsl,hsu⟩ := gac14Sim_hit hv hj
    obtain ⟨kD,hd⟩ := gac14Decode_run hj (r := v)
    obtain ⟨k,hp⟩ := gac14Probe_run Q A W Y input s b p
      (gac14Run_append hs Q) (gac14Run_append hd Q) hr
    refine ⟨k,_,hp,by omega,?_⟩
    simp only [gac14Upper,gac14ProbeBound,gac14DecodeW]
    omega
  | @timeout n b c p s r os ht h ih =>
    obtain ⟨kR,NR,hr,hl,hu⟩ := ih
    obtain ⟨kS,NS,hs,hsl,hsu⟩ := gac14Sim_timeout A Y b ht
    obtain ⟨kD,hd⟩ := gac14Decode_timeout b
    obtain ⟨k,hp⟩ := gac14Probe_run Q A W Y input s b p
      (gac14Run_append hs Q) (gac14Run_append hd Q) hr
    refine ⟨k,_,hp,by omega,?_⟩
    simp only [gac14Upper,gac14ProbeBound,gac14ObsCode]
    omega

end Gat
end TreeCalculus

/-
# Runtime loop primitives with explicit rule costs

Pure data compilation accepts an explicit map into the runtime environment;
only the scoped public variables can be mapped. Unary normalization is actual
recursive code. A bounded weighted FO interpreter computes the exact weight
of the existing bounded simulator, using its proved 4000(b+1) bound. Thus the
cost function does not choose a desired whole-controller runtime witness.

Not proved here. EvalC rule cost is not allocation, physical time, output
serialization size or peak live storage. No heap or external communication interface is imported.
-/
import TreeCalculus.GatAdaptiveLoop15Source

namespace TreeCalculus
namespace Gat

def r15LoopLift {n : Nat} (ix : Fin n → Nat) : Fin (n+1) → Nat :=
  Fin.cases 0 (fun i => ix i + 1)

def r15LoopOne (i : Nat) : Fin 1 → Nat := fun _ => i

def r15LoopTwo (i j : Nat) : Fin 2 → Nat := Fin.cases i (fun _ => j)

def r15LoopDataFO : {n : Nat} → gac14Data n → (Fin n → Nat) → Tree.FO
  | _, .lit t, _ => gac14Lit t
  | _, .var i, ix => .var (ix i)
  | _, .stem d, ix => .stem (r15LoopDataFO d ix)
  | _, .fork d e, ix => .fork (r15LoopDataFO d ix) (r15LoopDataFO e ix)
  | _, .split d z u f, ix => .case (r15LoopDataFO d ix) (r15LoopDataFO z ix)
      (r15LoopDataFO u (r15LoopLift ix))
      (r15LoopDataFO f (r15LoopLift (r15LoopLift ix)))

def r15LoopDataW : {n : Nat} → gac14Data n → (Fin n → Nat) → (Fin n → Tree) → Nat
  | _, .lit t, _, _ => gac14LitW t
  | _, .var i, ix, _ => 14 * ix i + 17
  | _, .stem d, ix, s => r15LoopDataW d ix s + 9
  | _, .fork d e, ix, s => r15LoopDataW d ix s + r15LoopDataW e ix s + 17
  | _, .split d z u f, ix, s =>
    match gac14DataEval d s with
    | .leaf => r15LoopDataW d ix s + r15LoopDataW z ix s + 26
    | .stem a => r15LoopDataW d ix s +
        r15LoopDataW u (r15LoopLift ix) (gac14Push a s) + 130
    | .fork a b => r15LoopDataW d ix s +
        r15LoopDataW f (r15LoopLift (r15LoopLift ix))
          (gac14Push b (gac14Push a s)) + 425

theorem r15LoopMap_push {n : Nat} {env : List Tree} {ix : Fin n → Nat}
    {s : Fin n → Tree} (h : ∀ i, env[ix i]? = some (s i)) (a : Tree) :
    ∀ i, (a :: env)[r15LoopLift ix i]? = some (gac14Push a s i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simpa [r15LoopLift, gac14Push] using h j

theorem r15LoopData_run (P : List Tree.FO) : ∀ {n : Nat} (d : gac14Data n)
    (ix : Fin n → Nat) (s : Fin n → Tree) (env : List Tree),
    (∀ i, env[ix i]? = some (s i)) →
    ∃ k, Tree.gcRunC P env (r15LoopDataFO d ix) (gac14DataEval d s) k
      (r15LoopDataW d ix s) := by
  intro n d
  induction d with
  | lit t => intro ix s env _; exact gac14Lit_run P env t
  | var i => intro ix s env h; exact ⟨_, .var (h i)⟩
  | stem d ih =>
    intro ix s env h
    obtain ⟨k,hr⟩ := ih ix s env h
    exact ⟨_, .stem hr⟩
  | fork d e ihd ihe =>
    intro ix s env h
    obtain ⟨kd,hd⟩ := ihd ix s env h
    obtain ⟨ke,he⟩ := ihe ix s env h
    exact ⟨_, .fork hd he⟩
  | split d z u f ihd ihz ihu ihf =>
    intro ix s env h
    obtain ⟨kd,hd⟩ := ihd ix s env h
    cases he : gac14DataEval d s with
    | leaf =>
      obtain ⟨kz,hz⟩ := ihz ix s env h
      rw [he] at hd
      exact ⟨_, by simpa only [r15LoopDataFO, gac14DataEval, r15LoopDataW, he]
        using Tree.gcRunC.caseLeaf hd hz⟩
    | stem a =>
      obtain ⟨ku,hu⟩ := ihu (r15LoopLift ix) (gac14Push a s) (a::env)
        (r15LoopMap_push h a)
      rw [he] at hd
      exact ⟨_, by simpa only [r15LoopDataFO, gac14DataEval, r15LoopDataW, he]
        using Tree.gcRunC.caseStem hd hu⟩
    | fork a b =>
      obtain ⟨kf,hf⟩ := ihf (r15LoopLift (r15LoopLift ix))
        (gac14Push b (gac14Push a s)) (b::a::env)
        (r15LoopMap_push (r15LoopMap_push h a) b)
      rw [he] at hd
      exact ⟨_, by simpa only [r15LoopDataFO, gac14DataEval, r15LoopDataW, he]
        using Tree.gcRunC.caseFork hd hf⟩

theorem r15LoopData_one (P : List Tree.FO) (env : List Tree) (d : gac14Data 1)
    (i : Nat) (s : Tree) (h : env[i]? = some s) :
    ∃ k, Tree.gcRunC P env (r15LoopDataFO d (r15LoopOne i))
      (gac14DataEval d (r15LoopStore s)) k
      (r15LoopDataW d (r15LoopOne i) (r15LoopStore s)) := by
  apply r15LoopData_run
  intro j
  have hj : j = 0 := Fin.ext (by omega)
  subst j
  exact h

theorem r15LoopData_two (P : List Tree.FO) (env : List Tree) (d : gac14Data 2)
    (i j : Nat) (o s : Tree) (hi : env[i]? = some o) (hj : env[j]? = some s) :
    ∃ k, Tree.gcRunC P env (r15LoopDataFO d (r15LoopTwo i j))
      (gac14DataEval d (r15LoopPairStore o s)) k
      (r15LoopDataW d (r15LoopTwo i j) (r15LoopPairStore o s)) := by
  apply r15LoopData_run
  intro k
  refine Fin.cases ?_ (fun l => ?_) k
  · exact hi
  · have hl : l = 0 := Fin.ext (by omega)
    subst l
    exact hj

/-- Function 6: canonicalize any data tree to its leading-stem numeral. -/
def r15LoopNormF : Tree.FO :=
  .case (.var 0) .leaf (.stem (.call 6 (.var 0))) .leaf

def r15LoopNormW : Tree → Nat
  | .leaf => 44
  | .stem t => 342 + r15LoopNormW t
  | .fork _ _ => 443

theorem r15LoopNorm_run (P : List Tree.FO) (hp : P[6]? = some r15LoopNormF) : ∀ t,
    ∃ k, Tree.gcRunC P [t] r15LoopNormF (Tree.num (gac14Unary t)) k
      (r15LoopNormW t)
  | .leaf => ⟨_, Tree.gcRunC.caseLeaf (.var rfl) .leaf⟩
  | .fork _ _ => ⟨_, Tree.gcRunC.caseFork (.var rfl) .leaf⟩
  | .stem t => by
    obtain ⟨k,hr⟩ := r15LoopNorm_run P hp t
    simp only [gac14Unary, Tree.num]
    exact garMk (Tree.gcRunC.caseStem (.var rfl)
      (.stem (.call (.var rfl) hp hr))) (by simp [r15LoopNormW] <;> omega)

/-- A total, bounded weighted interpreter. Fuel bounds derivation depth;
returned Nat counts the exact compiled EvalC rules, not this host function. -/
def r15LoopMeter (P : List Tree.FO) : Nat → List Tree → Tree.FO → Option (Tree × Nat)
  | 0, _, _ => none
  | fuel+1, env, e =>
    match e with
    | .var i => (env[i]?).map fun t => (t, 14*i+17)
    | .leaf => some (.leaf,1)
    | .stem e => do
      let (t,n) ← r15LoopMeter P fuel env e
      return (.stem t,n+9)
    | .fork e f => do
      let (t,n) ← r15LoopMeter P fuel env e
      let (u,m) ← r15LoopMeter P fuel env f
      return (.fork t u,n+m+17)
    | .case e z s f => do
      let (t,n) ← r15LoopMeter P fuel env e
      let (r,m,c) ← match t with
        | .leaf => (r15LoopMeter P fuel env z).map fun (r,m) => (r,m,26)
        | .stem a => (r15LoopMeter P fuel (a::env) s).map fun (r,m) => (r,m,130)
        | .fork a b => (r15LoopMeter P fuel (b::a::env) f).map fun (r,m) => (r,m,425)
      return (r,n+m+c)
    | .call f e => do
      let (a,n) ← r15LoopMeter P fuel env e
      let body ← P[f]?
      let (r,m) ← r15LoopMeter P fuel [a] body
      return (r,n+m+f+163)

theorem r15LoopNodes_le {P : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r : Tree} {k N : Nat} (h : Tree.gcRunC P env e r k N) : k ≤ N := by
  induction h <;> omega

theorem r15LoopMeter_of_run {P : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r : Tree} {k N : Nat} (h : Tree.gcRunC P env e r k N) :
    ∀ fuel, k < fuel → r15LoopMeter P fuel env e = some (r,N) := by
  induction h with
  | var hv =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [r15LoopMeter, hv]
  | leaf =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | stem h ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [r15LoopMeter, ih fuel (by omega)]
  | fork h1 h2 ih1 ih2 =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [r15LoopMeter, ih1 fuel (by omega), ih2 fuel (by omega)]
  | caseLeaf h1 h2 ih1 ih2 =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [r15LoopMeter, ih1 fuel (by omega), ih2 fuel (by omega)]
  | caseStem h1 h2 ih1 ih2 =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [r15LoopMeter, ih1 fuel (by omega), ih2 fuel (by omega)]
  | caseFork h1 h2 ih1 ih2 =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [r15LoopMeter, ih1 fuel (by omega), ih2 fuel (by omega)]
  | call h1 hp h2 ih1 ih2 =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp [r15LoopMeter, ih1 fuel (by omega), hp, ih2 fuel (by omega)]

def r15LoopSimW (b : Nat) (Y A : Tree) : Nat :=
  ((r15LoopMeter gac14ObsProg (4000*(b+1)+1)
    [.fork (Tree.num b) (.fork Y A)] garSimF).getD (.leaf,0)).2

theorem r15LoopSim_run (b : Nat) (Y A : Tree) :
    ∃ k, Tree.gcRunC gac14ObsProg [.fork (Tree.num b) (.fork Y A)] garSimF
      (gac14RawCode b (gac14Observe b Y A)) k (r15LoopSimW b Y A) ∧
      r15LoopSimW b Y A ≤ 4000*(b+1) := by
  have hex : ∃ k N, Tree.gcRunC gac14ObsProg [.fork (Tree.num b) (.fork Y A)]
      garSimF (gac14RawCode b (gac14Observe b Y A)) k N ∧ N ≤ 4000*(b+1) := by
    cases ho : gac14Observe b Y A with
    | none =>
      obtain ⟨k,N,h,hl,hu⟩ := gac14Sim_timeout A Y b (gac14Observe_none.1 ho)
      exact ⟨k,N,h,hu⟩
    | some o =>
      obtain ⟨hr,hj⟩ := gac14Observe_hit.1 ho
      obtain ⟨k,N,h,hl,hu⟩ := gac14Sim_hit hr hj
      exact ⟨k,N,h,by omega⟩
  obtain ⟨k,N,h,hu⟩ := hex
  have hk := r15LoopNodes_le h
  have hm := r15LoopMeter_of_run h (4000*(b+1)+1) (by omega)
  have he : r15LoopSimW b Y A = N := by simp [r15LoopSimW, hm]
  rw [he]
  exact ⟨k,h,hu⟩

theorem r15LoopDecode_run (b : Nat) (Y A : Tree) :
    ∃ k, Tree.gcRunC gac14ObsProg
      [.fork (Tree.num b) (gac14RawCode b (gac14Observe b Y A))]
      gac14DecodeF (gac14ObsCode (gac14Observe b Y A)) k
      (gac14DecodeW b (gac14Observe b Y A)) := by
  cases ho : gac14Observe b Y A with
  | none => exact gac14Decode_timeout b
  | some o => exact gac14Decode_run (gac14Observe_hit.1 ho).2

end Gat
end TreeCalculus

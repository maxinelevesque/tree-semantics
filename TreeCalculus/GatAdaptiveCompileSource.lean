/-
# A finite observation-only adaptive controller language

**`gac14Observe_hit`** identifies successful bounded observations with actual
`EvalC` results and exact costs. **`gac14Observe_none`** identifies timeout
with absence of any run within the budget. **`gac14Exec_total`** gives a finite
source trace for every controller and opponent; **`gac14Exec_policy`** embeds
these traces into the existing adaptive policy semantics.

Controller syntax has finite first-order data expressions, store updates,
shape tests and bounded probes. Its variables range only over stored data.
The initial store is empty; observations add only a result and exact cost,
or timeout. Raw opponent/self code is an argument solely of the probe
semantics, never of data evaluation or policy construction.

Not proved here. Compilation and its actual tree costs are separate modules.
No randomized, parallel or memoized simulation is included. This language
uses literal probe budgets selected by finite control flow.
-/
import TreeCalculus.GatArenaDilemma

namespace TreeCalculus
namespace Gat

def gac14Push {n : Nat} (v : Tree) (s : Fin n → Tree) : Fin (n+1) → Tree :=
  Fin.cases v s

def gac14Empty : Fin 0 → Tree := fun i => Fin.elim0 i

def gac14ObsCode : Option (Tree × Nat) → Tree
  | none => .leaf
  | some (r, j) => .fork r (Tree.num j)

/-- No constructor receives opponent or self code, or arbitrary executable code. -/
inductive gac14Data : Nat → Type where
  | lit {n : Nat} (t : Tree) : gac14Data n
  | var {n : Nat} (i : Fin n) : gac14Data n
  | stem {n : Nat} (d : gac14Data n) : gac14Data n
  | fork {n : Nat} (d e : gac14Data n) : gac14Data n
  | split {n : Nat} (d z : gac14Data n) (s : gac14Data (n+1))
      (f : gac14Data (n+2)) : gac14Data n

def gac14DataEval : {n : Nat} → gac14Data n → (Fin n → Tree) → Tree
  | _, .lit t, _ => t
  | _, .var i, s => s i
  | _, .stem d, s => .stem (gac14DataEval d s)
  | _, .fork d e, s => .fork (gac14DataEval d s) (gac14DataEval e s)
  | _, .split d z u f, s =>
    match gac14DataEval d s with
    | .leaf => gac14DataEval z s
    | .stem a => gac14DataEval u (gac14Push a s)
    | .fork a b => gac14DataEval f (gac14Push b (gac14Push a s))

/-- A structural rank replaces unrestricted jumps or higher-order continuations. -/
inductive gac14Ctl : Nat → Type where
  | ret {n : Nat} (d : gac14Data n) : gac14Ctl n
  | save {n : Nat} (d : gac14Data n) (p : gac14Ctl (n+1)) : gac14Ctl n
  | split {n : Nat} (d : gac14Data n) (z : gac14Ctl n) (s : gac14Ctl (n+1))
      (f : gac14Ctl (n+2)) : gac14Ctl n
  | probe {n : Nat} (b : Nat) (p : gac14Ctl (n+1)) : gac14Ctl n

/-- The finite source policy sees only controller data and observations. -/
def gac14Policy : {n : Nat} → gac14Ctl n → (Fin n → Tree) → gadPolicy
  | _, .ret d, s => .stop (gac14DataEval d s)
  | _, .save d p, s => gac14Policy p (gac14Push (gac14DataEval d s) s)
  | _, .split d z u f, s =>
    match gac14DataEval d s with
    | .leaf => gac14Policy z s
    | .stem a => gac14Policy u (gac14Push a s)
    | .fork a b => gac14Policy f (gac14Push b (gac14Push a s))
  | _, .probe b p, s => .probe b (fun o => gac14Policy p (gac14Push (gac14ObsCode o) s))

/-- A finite structural rank; every probe continuation has smaller rank. -/
def gac14Rank : {n : Nat} → gac14Ctl n → Nat
  | _, .ret _ => 1
  | _, .save _ p => gac14Rank p + 1
  | _, .split _ z u f => gac14Rank z + gac14Rank u + gac14Rank f + 1
  | _, .probe _ p => gac14Rank p + 1

/-- A computable observation; the machine's transition fuel is sufficient for
all EvalC runs within b, and the reported rule cost is checked separately. -/
def gac14Observe (b : Nat) (Y A : Tree) : Option (Tree × Nat) :=
  match Tree.fxRun (3*b+1) Y A with
  | none => none
  | some (r, j) => if j ≤ b then some (r, j) else none

theorem gac14Observe_hit {b j : Nat} {Y A r : Tree} :
    gac14Observe b Y A = some (r,j) ↔ Tree.EvalC Y A r j ∧ j ≤ b := by
  constructor
  · intro h
    unfold gac14Observe at h
    cases hm : Tree.fxRun (3*b+1) Y A with
    | none => simp [hm] at h
    | some v =>
      rcases v with ⟨s, k⟩
      by_cases hk : k ≤ b
      · simp [hm, hk] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Tree.fxRun_sound hm, hk⟩
      · simp [hm, hk] at h
  · rintro ⟨hr, hj⟩
    have hm := Tree.fxRun_complete hr (n := 3*b+1) (by omega)
    simp [gac14Observe, hm, hj]

theorem gac14Observe_none {b : Nat} {Y A : Tree} :
    gac14Observe b Y A = none ↔ ∀ r j, Tree.EvalC Y A r j → b < j := by
  constructor
  · intro h r j hj
    apply Nat.lt_of_not_le
    intro hb
    have he := gac14Observe_hit.2 ⟨hj, hb⟩
    rw [h] at he
    cases he
  · intro h
    cases ho : gac14Observe b Y A with
    | none => rfl
    | some v =>
      obtain ⟨hr, hj⟩ := gac14Observe_hit.1 ho
      have := h v.1 v.2 hr
      omega

/-- Finite recorded observations, with separate charge for every probe. -/
inductive gac14Exec (A Y : Tree) : {n : Nat} → gac14Ctl n → (Fin n → Tree) →
    List (Option (Tree × Nat)) → Tree → Nat → Prop where
  | ret {n : Nat} (d : gac14Data n) (s : Fin n → Tree) :
      gac14Exec A Y (.ret d) s [] (gac14DataEval d s) 0
  | save {n : Nat} {d : gac14Data n} {p : gac14Ctl (n+1)} {s : Fin n → Tree}
      {os : List (Option (Tree × Nat))} {r : Tree} {c : Nat} :
      gac14Exec A Y p (gac14Push (gac14DataEval d s) s) os r c →
      gac14Exec A Y (.save d p) s os r c
  | splitLeaf {n : Nat} {d : gac14Data n} {z : gac14Ctl n} {u : gac14Ctl (n+1)}
      {f : gac14Ctl (n+2)} {s : Fin n → Tree} {os : List (Option (Tree × Nat))}
      {r : Tree} {c : Nat} : gac14DataEval d s = .leaf → gac14Exec A Y z s os r c →
      gac14Exec A Y (.split d z u f) s os r c
  | splitStem {n : Nat} {d : gac14Data n} {z : gac14Ctl n} {u : gac14Ctl (n+1)}
      {f : gac14Ctl (n+2)} {s : Fin n → Tree} {os : List (Option (Tree × Nat))}
      {a r : Tree} {c : Nat} : gac14DataEval d s = .stem a →
      gac14Exec A Y u (gac14Push a s) os r c → gac14Exec A Y (.split d z u f) s os r c
  | splitFork {n : Nat} {d : gac14Data n} {z : gac14Ctl n} {u : gac14Ctl (n+1)}
      {f : gac14Ctl (n+2)} {s : Fin n → Tree} {os : List (Option (Tree × Nat))}
      {a b r : Tree} {c : Nat} : gac14DataEval d s = .fork a b →
      gac14Exec A Y f (gac14Push b (gac14Push a s)) os r c →
      gac14Exec A Y (.split d z u f) s os r c
  | hit {n : Nat} {b j c : Nat} {p : gac14Ctl (n+1)} {s : Fin n → Tree}
      {v r : Tree} {os : List (Option (Tree × Nat))} :
      Tree.EvalC Y A v j → j ≤ b →
      gac14Exec A Y p (gac14Push (gac14ObsCode (some (v,j))) s) os r c →
      gac14Exec A Y (.probe b p) s (some (v,j)::os) r (j+1+c)
  | timeout {n : Nat} {b c : Nat} {p : gac14Ctl (n+1)} {s : Fin n → Tree}
      {r : Tree} {os : List (Option (Tree × Nat))} :
      (∀ v j, Tree.EvalC Y A v j → b < j) →
      gac14Exec A Y p (gac14Push .leaf s) os r c →
      gac14Exec A Y (.probe b p) s (none::os) r (b+1+c)

/-- Source traces have a syntax-bounded number of probes, independently of data. -/
theorem gac14Exec_rank {A Y : Tree} {n : Nat} {p : gac14Ctl n} {s : Fin n → Tree}
    {os : List (Option (Tree × Nat))} {r : Tree} {c : Nat}
    (h : gac14Exec A Y p s os r c) : os.length ≤ gac14Rank p := by
  induction h with
  | ret d s => simp [gac14Rank]
  | save h ih => simp only [gac14Rank]; omega
  | splitLeaf he h ih => simp only [gac14Rank]; omega
  | splitStem he h ih => simp only [gac14Rank]; omega
  | splitFork he h ih => simp only [gac14Rank]; omega
  | hit hv hj h ih => simp only [List.length_cons,gac14Rank]; omega
  | timeout ht h ih => simp only [List.length_cons,gac14Rank]; omega

theorem gac14Exec_total (A Y : Tree) : ∀ {n : Nat} (p : gac14Ctl n) (s : Fin n → Tree),
    ∃ os r c, gac14Exec A Y p s os r c := by
  intro n p
  induction p with
  | ret d => intro s; exact ⟨[], _, 0, .ret d s⟩
  | save d p ih =>
    intro s
    obtain ⟨os,r,c,h⟩ := ih (gac14Push (gac14DataEval d s) s)
    exact ⟨os,r,c,.save h⟩
  | split d z u f ihz ihu ihf =>
    intro s
    cases hd : gac14DataEval d s with
    | leaf => obtain ⟨os,r,c,h⟩ := ihz s; exact ⟨os,r,c,.splitLeaf hd h⟩
    | stem a => obtain ⟨os,r,c,h⟩ := ihu (gac14Push a s); exact ⟨os,r,c,.splitStem hd h⟩
    | fork a b =>
      obtain ⟨os,r,c,h⟩ := ihf (gac14Push b (gac14Push a s))
      exact ⟨os,r,c,.splitFork hd h⟩
  | probe b p ih =>
    intro s
    cases ho : gac14Observe b Y A with
    | none =>
      obtain ⟨os,r,c,h⟩ := ih (gac14Push .leaf s)
      exact ⟨none::os,r,b+1+c,.timeout (gac14Observe_none.1 ho) h⟩
    | some v =>
      obtain ⟨hv,hj⟩ := gac14Observe_hit.1 ho
      obtain ⟨os,r,c,h⟩ := ih (gac14Push (gac14ObsCode (some v)) s)
      exact ⟨some v::os,r,v.2+1+c,.hit hv hj h⟩

theorem gac14Exec_policy {A Y : Tree} {n : Nat} {p : gac14Ctl n} {s : Fin n → Tree}
    {os : List (Option (Tree × Nat))} {r : Tree} {c : Nat}
    (h : gac14Exec A Y p s os r c) : gadExec A Y (gac14Policy p s) r c := by
  induction h with
  | ret d s => exact .stop _
  | save h ih => exact ih
  | splitLeaf hd h ih => simpa only [gac14Policy, hd] using ih
  | splitStem hd h ih => simpa only [gac14Policy, hd] using ih
  | splitFork hd h ih => simpa only [gac14Policy, hd] using ih
  | hit hv hj h ih => exact .hit hv hj ih
  | timeout ht h ih => exact .timeout ht ih

/-- Conversely every policy execution has a finite source observation trace. -/
theorem gac14Exec_of_policy {A Y : Tree} : ∀ {n : Nat} (p : gac14Ctl n) (s : Fin n → Tree)
    {r : Tree} {c : Nat}, gadExec A Y (gac14Policy p s) r c →
    ∃ os, gac14Exec A Y p s os r c := by
  intro n p
  induction p with
  | ret d => intro s r c h; cases h; exact ⟨[],.ret d s⟩
  | save d p ih =>
    intro s r c h
    obtain ⟨os,hh⟩ := ih (gac14Push (gac14DataEval d s) s) h
    exact ⟨os,.save hh⟩
  | split d z u f ihz ihu ihf =>
    intro s r c h
    cases hd : gac14DataEval d s with
    | leaf =>
      obtain ⟨os,hh⟩ := ihz s (by simpa only [gac14Policy, hd] using h)
      exact ⟨os,.splitLeaf hd hh⟩
    | stem a =>
      obtain ⟨os,hh⟩ := ihu (gac14Push a s) (by simpa only [gac14Policy, hd] using h)
      exact ⟨os,.splitStem hd hh⟩
    | fork a b =>
      obtain ⟨os,hh⟩ := ihf (gac14Push b (gac14Push a s))
        (by simpa only [gac14Policy, hd] using h)
      exact ⟨os,.splitFork hd hh⟩
  | probe b p ih =>
    intro s r c h
    cases h with
    | hit hv hj rest =>
      obtain ⟨os,hh⟩ := ih _ rest
      exact ⟨_::os,.hit hv hj hh⟩
    | timeout ht rest =>
      obtain ⟨os,hh⟩ := ih _ rest
      exact ⟨none::os,.timeout ht hh⟩

end Gat
end TreeCalculus

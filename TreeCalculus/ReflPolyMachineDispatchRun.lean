/-
# Operational finite word-machine dispatch

**`rpc14MachineProject_run`** realizes fixed-depth field projection.
**`rpc14MachineRow_run`** selects the literal table reference from both stack
tops; **`rpc14MachineSelect_run`** additionally selects the finite-control row.
All conclusions use actual first-order `Run`; call contracts are explicit
interfaces to the separately generated transfer definitions.

Not proved here. The generic call interfaces must be discharged by generated
definitions before these lemmas give a machine compiler. No unchecked host
transition primitive is added to FO.
-/
import TreeCalculus.ReflPolyMachineDispatch

namespace TreeCalculus
namespace Tree

def rpc14MachineProjectValue : List Bool → Tree → Tree
  | [], t => t
  | _ :: _, leaf => leaf
  | _ :: path, stem t => rpc14MachineProjectValue path t
  | b :: path, fork l r => rpc14MachineProjectValue path (if b then l else r)

theorem rpc14MachineProject_run (P : List FO) (path : List Bool) :
    ∀ env i t, env[i]? = some t →
      Run P env (rpc14MachineProjectFO path i) (rpc14MachineProjectValue path t) := by
  induction path with
  | nil => intro env i t hi; exact .var hi
  | cons b path ih =>
    intro env i t hi
    cases t with
    | leaf => exact .caseLeaf (.var hi) .leaf
    | stem t => exact .caseStem (.var hi) (ih _ 0 t rfl)
    | fork l r =>
      cases b with
      | false => exact .caseFork (.var hi) (ih _ 0 r rfl)
      | true => exact .caseFork (.var hi) (ih _ 1 l rfl)

def rpc14MachineCallSpec (P : List FO) (f : Nat) (c r : Rpc14WordMachineCfg) : Prop :=
  ∃ body, P[f]? = some body ∧
    Run P [fork leaf (rpc14MachineEncode c)] body (rpc14MachineEncode r)

theorem rpc14MachineCall_run (P : List FO) (env : List Tree) (f i : Nat)
    (c r : Rpc14WordMachineCfg) (hf : rpc14MachineCallSpec P f c r)
    (hi : env[i]? = some (rpc14MachineEncode c)) :
    Run P env (rpc14MachineCallFO f i) (rpc14MachineEncode r) := by
  obtain ⟨body, hb, hr⟩ := hf
  exact .call (.fork .leaf (.var hi)) hb hr

def rpc14MachineTopPick (f0 f1 f2 : Nat) : Option Bool → Nat
  | none => f0
  | some false => f1
  | some true => f2

theorem rpc14MachineTop_lookup (row : List Nat) (base : Nat) (o : Option Bool) :
    rpc14MachineTopPick (row[base]?.getD 0) (row[base+1]?.getD 0)
      (row[base+2]?.getD 0) o = row[base + rpc14MachineTag o]?.getD 0 := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem rpc14MachineTop_run (P : List FO) (env : List Tree) (path : List Bool)
    (f0 f1 f2 i : Nat) (c : Rpc14WordMachineCfg) (w : List Bool)
    (S : Nat → Rpc14WordMachineCfg)
    (hi : env[i]? = some (rpc14MachineEncode c))
    (hp : rpc14MachineProjectValue path (rpc14MachineEncode c) = rpcEncode w leaf)
    (h0 : rpc14MachineCallSpec P f0 c (S f0))
    (h1 : rpc14MachineCallSpec P f1 c (S f1))
    (h2 : rpc14MachineCallSpec P f2 c (S f2)) :
    Run P env (rpc14MachineTopFO path f0 f1 f2 i)
      (rpc14MachineEncode (S (rpc14MachineTopPick f0 f1 f2 w.head?))) := by
  have hg := rpc14MachineProject_run P path env i (rpc14MachineEncode c) hi
  rw [hp] at hg
  cases w with
  | nil => exact .caseLeaf hg (rpc14MachineCall_run P env f0 i c _ h0 hi)
  | cons b w =>
    cases b with
    | false =>
      exact .caseStem hg
        (rpc14MachineCall_run P _ f1 (i+1) c _ h1 (by simpa using hi))
    | true =>
      exact .caseFork hg
        (rpc14MachineCall_run P _ f2 (i+2) c _ h2 (by simpa using hi))

theorem rpc14MachineRight_run (P : List FO) (env : List Tree) (row : List Nat)
    (base i : Nat) (c : Rpc14WordMachineCfg) (S : Nat → Rpc14WordMachineCfg)
    (hi : env[i]? = some (rpc14MachineEncode c))
    (hf : ∀ k : Nat, rpc14MachineCallSpec P (row[k]?.getD 0) c (S (row[k]?.getD 0))) :
    Run P env (rpc14MachineTopFO [false, false]
      (row[base]?.getD 0) (row[base+1]?.getD 0) (row[base+2]?.getD 0) i)
      (rpc14MachineEncode (S (row[base + rpc14MachineTag c.right.head?]?.getD 0))) := by
  rw [← rpc14MachineTop_lookup row base c.right.head?]
  exact rpc14MachineTop_run P env _ _ _ _ i c c.right S hi rfl
    (hf base) (hf (base+1)) (hf (base+2))

theorem rpc14MachineRow_run (P : List FO) (env : List Tree) (row : List Nat)
    (i : Nat) (c : Rpc14WordMachineCfg) (S : Nat → Rpc14WordMachineCfg)
    (hi : env[i]? = some (rpc14MachineEncode c))
    (hf : ∀ k : Nat, rpc14MachineCallSpec P (row[k]?.getD 0) c (S (row[k]?.getD 0))) :
    Run P env (rpc14MachineRowFO row i)
      (rpc14MachineEncode
        (S (row[3 * rpc14MachineTag c.left.head? + rpc14MachineTag c.right.head?]?.getD 0))) := by
  have hg := rpc14MachineProject_run P [false, true] env i (rpc14MachineEncode c) hi
  change Run P env (rpc14MachineProjectFO [false, true] i) (rpcEncode c.left leaf) at hg
  cases hl : c.left with
  | nil =>
    rw [hl] at hg
    apply Run.caseLeaf hg
    simpa [rpc14MachineTag] using rpc14MachineRight_run P env row 0 i c S hi hf
  | cons b w =>
    cases b with
    | false =>
      rw [hl] at hg
      apply Run.caseStem hg
      simpa [rpc14MachineTag] using
        rpc14MachineRight_run P _ row 3 (i+1) c S (by simpa using hi) hf
    | true =>
      rw [hl] at hg
      apply Run.caseFork hg
      simpa [rpc14MachineTag] using
        rpc14MachineRight_run P _ row 6 (i+2) c S (by simpa using hi) hf

def rpc14MachineRefPick (rows : List (List Nat)) (q : Nat) (c : Rpc14WordMachineCfg) : Nat :=
  ((rows[q]?).getD [])[3 * rpc14MachineTag c.left.head? + rpc14MachineTag c.right.head?]?.getD 0

theorem rpc14MachineSelect_run (P : List FO) (rows : List (List Nat))
    (c : Rpc14WordMachineCfg) (S : Nat → Rpc14WordMachineCfg)
    (h0 : rpc14MachineCallSpec P 0 c (S 0))
    (hr : ∀ row ∈ rows, ∀ k : Nat, rpc14MachineCallSpec P (row[k]?.getD 0) c (S (row[k]?.getD 0))) :
    ∀ env i q, env[i]? = some (rpc14MachineEncode c) → env[0]? = some (num q) →
      Run P env (rpc14MachineSelectFO rows i)
        (rpc14MachineEncode (S (rpc14MachineRefPick rows q c))) := by
  induction rows with
  | nil =>
    intro env i q hi _
    exact rpc14MachineCall_run P env 0 i c _ h0 hi
  | cons row rows ih =>
    intro env i q hi hq
    cases q with
    | zero =>
      apply Run.caseLeaf (.var hq)
      exact rpc14MachineRow_run P env row i c S hi (hr row (by simp))
    | succ q =>
      apply Run.caseStem (.var hq)
      exact ih (fun row hrow => hr row (by simp [hrow])) _ (i+1) q
        (by simpa using hi) rfl

end Tree
end TreeCalculus

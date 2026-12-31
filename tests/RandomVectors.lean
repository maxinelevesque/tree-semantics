/-
Random differential vectors: pseudo-random pairs of trees, evaluated by the
verified evaluator `runDisp` (`TreeCalculus/Reference.lean`, equal to
`EvalDisp` by `evalDisp_iff_run`). Unlike `tests/disp-vectors.json`, these
results come from compiled evaluation, not from the kernel.

    lake env lean tests/RandomVectors.lean > tests/disp-random.json
-/
import TreeCalculus
open TreeCalculus.Tree

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- A pseudo-random tree of depth at most `d`, and the next seed. -/
def gen : Nat → Nat → TreeCalculus.Tree × Nat
  | 0, s => (leaf, lcg s)
  | d + 1, s =>
    let s := lcg s
    match (s / 65536) % 5 with
    | 0 => (leaf, s)
    | 1 => let (u, s) := gen d s; (stem u, s)
    | _ => let (u, s) := gen d s; let (v, s) := gen d s; (fork u v, s)

def jsonStr (s : String) : String := "\"" ++ s ++ "\""

/-- `n` attempts with programs of depth `df`, arguments of depth `dx`, keeping
runs of at least `minSteps` steps. -/
def entries (df dx minSteps : Nat) : Nat → Nat → List String → List String
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let (f, s) := gen df s
    let (x, s) := gen dx s
    match runDisp 2000 f x with
    | some (r, k) =>
      if (toDisp r).length < 2000 && minSteps ≤ k then
        entries df dx minSteps n s (("  {\"name\": \"random " ++ toString df ++ "/" ++ toString n ++ "\", \"f\": " ++ jsonStr (toDisp f) ++
          ", \"x\": " ++ jsonStr (toDisp x) ++ ", \"result\": " ++ jsonStr (toDisp r) ++
          ", \"steps\": " ++ toString k ++ "}") :: acc)
      else entries df dx minSteps n s acc
    | none => entries df dx minSteps n s acc

#eval IO.println ("{\"source\": \"tests/RandomVectors.lean (runDisp, compiled evaluation)\",\n \"vectors\": [\n" ++
  ",\n".intercalate (entries 6 4 0 6000 2026 [] ++ entries 10 6 20 20000 7 []) ++ "\n]}")

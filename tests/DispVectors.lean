/-
Export the kernel-checked conformance vectors of `TreeCalculus/Reference.lean`
as JSON, with trees in disp's syntax:

    lake build && lake env lean tests/DispVectors.lean > tests/disp-vectors.json

Each entry: apply `f` to `x` on disp's eager evaluator with the memo off; the
result should be `result` and `counters.steps` should be `steps`
(`src/core/tree.ts`). `vectors_sound` proves each entry is an `EvalDisp` fact.
-/
import TreeCalculus
open TreeCalculus.Tree

def jsonStr (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def entry (v : Vector) : String :=
  "  {\"name\": " ++ jsonStr v.name ++ ",\n   \"f\": " ++ jsonStr (toDisp v.f) ++
  ",\n   \"x\": " ++ jsonStr (toDisp v.x) ++ ",\n   \"result\": " ++ jsonStr (toDisp v.r) ++
  ",\n   \"steps\": " ++ toString v.steps ++ "}"

#eval IO.println ("{\"source\": \"TreeCalculus/Reference.lean (vectors, vectors_ok, vectors_sound)\",\n" ++
  " \"semantics\": \"disp eager evaluation with the K-discard, memo off; steps count K, S and triage dispatches; leaf and stem are free; an S branch written as t t v is read off without an application\",\n" ++
  " \"disp_commit\": \"d57cfcf\",\n \"vectors\": [\n" ++
  ",\n".intercalate (vectors.map entry) ++ "\n]}")

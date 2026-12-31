// Run tree-semantics' conformance vectors against disp's eager evaluator.
// Usage: node --experimental-transform-types run.ts <disp>/src/core/tree.ts <vectors.json>
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [treePath, vectorsPath] = process.argv.slice(2);
const T = await import(pathToFileURL(treePath).href);

type Node = { head: true } | { app: Node[] };
function parse(src: string): any {
  const toks = src.match(/\(|\)|t/g) ?? [];
  let i = 0;
  function term(): any {
    const items: any[] = [];
    while (i < toks.length && toks[i] !== ")") {
      if (toks[i] === "t") { items.push("t"); i++; }
      else if (toks[i] === "(") { i++; items.push(term()); if (toks[i] !== ")") throw new Error("missing )"); i++; }
      else throw new Error("bad token " + toks[i]);
    }
    if (items[0] !== "t") throw new Error("head must be t");
    const args = items.slice(1);
    if (args.length === 0) return T.LEAF;
    if (args.length === 1) return T.stem(args[0] === "t" ? T.LEAF : args[0]);
    if (args.length === 2) return T.fork(args[0] === "t" ? T.LEAF : args[0], args[1] === "t" ? T.LEAF : args[1]);
    throw new Error("more than two arguments to t");
  }
  const r = term();
  if (i !== toks.length) throw new Error("trailing tokens");
  return r;
}

const data = JSON.parse(readFileSync(vectorsPath, "utf8"));
let pass = 0, fail = 0;
for (const v of data.vectors) {
  const st = T.freshState();
  st.applyMemoEntryLimit = 0;         // memo off: no writes, every fork-head dispatch is a miss
  T.setActive(st);
  const f = parse(v.f), x = parse(v.x), want = parse(v.result);
  let got: any, err = "";
  try { got = T.apply(f, x, { remaining: 1_000_000 }); } catch (e) { err = String(e); }
  const steps = st.counters.steps;
  const okResult = !err && got.id === want.id;
  const okSteps = steps === v.steps;
  if (okResult && okSteps) pass++; else fail++;
  console.log(`${okResult && okSteps ? "PASS" : "FAIL"}  steps disp=${steps} lean=${v.steps}  result ${okResult ? "agrees" : "DIFFERS" + (err ? " (" + err + ")" : "")}  — ${v.name}`);
}
console.log(`${pass} passed, ${fail} failed`);
process.exit(fail ? 1 : 0);

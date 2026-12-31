# disp and interaction nets: a survey

Source: a fresh clone of github.com/libdither/disp at `26e2509` (committed 2026-11-11 14:04 −0800), read
on 2026-11-11. I built and ran nothing from it. Paths are relative to the disp root, and `file:N` means
line N at that commit. The baseline is our earlier read at `fe53c8a` (2026-11-02), described in the earlier quantum study.

Each statement is tagged by where it comes from:
- **Code**: what the code does.
- **Claim**: what disp's docs or comments assert. Each one is marked as proved (in Lean), proved in prose,
  tested, or asserted.
- **Interpretation**: my reading. It is not Zya's.

## 0. Verdict first

1. **disp now has mechanized proofs.** Commit `496d220` (2026-11-09) adds `research/linear-ic-net/lean/`.
   It is core Lean 4.34.0, with no Mathlib, no `sorry` and no `axiom`. It proves the following for
   *any* polarized, deterministic interaction-net rule table with named agents and forwarders:
   - strong confluence;
   - unique results;
   - "every run has the same length".

   It instantiates these for a reflective **λ-calculus** net (13 kinds, 34 rules). It is not a
   tree-calculus net. Correctness against a reference interpreter is checked per program by
   `native_decide`, for every closed program up to size 9. "Simulation for all programs, as a proof, is
   open" (`research/linear-ic-net/README.md:59`). This parallels our `Nets.lean` closely (§7).
2. **The production net is unchanged since fe53c8a.** `git diff --stat fe53c8a HEAD -- evaluators/` is
   empty. The strand lattice and chip run tree-net's ROM: 14 custom agent kinds and 26 rules
   (`evaluators/tree-net/crate/src/rules.rs:261-335`). It also has opt-in tables:
   - 8 for superpositions;
   - 36 for movement views;
   - 82 + 4 for history and forgetting;
   - 74 for two-way programs.

   None of these are Lafont's γ/δ/ε. γ/δ/ε appear only as a search target
   (`research/COMBINATOR_SEARCH_PLAN.md`).
3. **The "linear version of trees" exists as two prototypes, neither in an evaluator:**
   - **LTC V5**, a 9-rule tree calculus with one node △, in which only K drops and only W copies. It is
     Python term rewriting with empirical checks.
   - **Reflective linear nets**, a λ-calculus whose variables are wires. These are in Python and Lean.

   The newest net design has "no tree constructor" (`research/linear-ic-net/nets/DESIGN.md:128`).
   Trees are becoming "one encoding among others" (`research/COMBINATOR_SEARCH_PLAN.md:83-85`).
4. **No new hardware or lattice work since fe53c8a.** The chip is one Verilog block unit. It is bit-exact
   against the simulator and synthesised on IHP 130 nm, but detailed routing is not clean. No formal
   property of the lattice is claimed beyond prose and tests. Liveness is explicitly open.

## 1. What changed since fe53c8a

**Code.** 14 commits from `fe53c8a` to `26e2509` (`git log fe53c8a..HEAD`).

| commit | date | what | IN-relevant? |
|---|---|---|---|
| `c6aa599`, `95d6bfb`, `cdfe615` | 4, 9, 11 Nov | confirmer library, types as recognizers, `JUDGE.html` | no (claim/type layer) |
| `198512c` | 9 Nov | `research/LENS_TYPE_THEORY_PRIOR_WORK.md`; `LOB_AND_CURRY.md` edits | no |
| **`496d220`** | **9 Nov** | **"Linear tree calculus, reflective interaction nets, and Lean theorems on net designs"**, 154 files, all under `research/linear-ic-net/` | **yes** |
| `26e2509` | 11 Nov | `research/awesome-langs/vine.md`: Vine/Ivy/IVM, "the net runtime disp's Rust net evaluator was modelled on, copying done by code, so one copier is enough" | context |
| others | 4–10 Nov | playground, CI, outline | no |

The following are byte-identical to fe53c8a:
- `evaluators/` (`tree-net`, `rust-ic-strands`, `rust-ic-linear-strands`, `rust-ic-net`);
- `research/interaction-combinator/`;
- `research/RULES_TO_LATTICE.md`, `REVERSIBLE_PIPELINE.md`, `COARSE_GRAINED_LATTICE.md`,
  `SIGNAL_FABRIC.md`, `PAST_CA_WORK.md`.

Our §5.1 summary of those is still current. Note that `TWO_RULES` has 74 rules (test at `rules.rs:1005`),
`RESID_RULES` 82 and `FORGET_RULES` 4 (`rules.rs:1011`). Neither `README.md` nor `EVALUATOR.md`
mentions `linear-ic-net` or the linear strands.

## 2. Agents and rules (question 1)

### 2.1 The several net systems in disp

| system | where | agents | rules | status |
|---|---|---|---|---|
| Rooted TC-Net | `research/interaction-combinator/tc-net.typ` §§3–4; `evaluators/rust-ic-net/crate/src/reduce.rs` | producers L, S, F, P (suspended application); consumers A, T1, T2, δˢ/δⁿ, ε, N | `reduce.rs:58-313` match arms | registered backend (`EVALUATOR.md:41`); prose theorems |
| **tree-net ROM** | `evaluators/tree-net/crate/src/rules.rs` | 14 (`ALL_TAGS`, `rules.rs:131`) | **26** `RULES` + 8 `SUP_RULES` | runs the abstract net, strand lattice (CPU/GPU), chip |
| movement views | same, `VIEW_RULES` (`rules.rs:717-809`) | +6 (K, Sx, B, C, I, W) | 36 | lattice `views=1` |
| keeping history | same, `RESID_RULES`, `FORGET_RULES` (`rules.rs:410-541`) | +38 (`RESID_TAGS`, `rules.rs:150`) | 82 + 4 | lattice CPU, `resid=1` |
| two-way programs | same, `TWO_RULES` (`rules.rs:543-715`) | +36 (`TWO_TAGS`, `rules.rs:142`) | 74 | lattice `two=1` |
| linear two-way net | `evaluators/rust-ic-linear-strands/tree-net/src/lin.rs`, `lin/rules.ts` | 62 (`lin.rs:7`), ≤ 4 ports | 218 | separate lattice copy |
| reflective linear nets (λ) | `research/linear-ic-net/nets/`, `lean/Tables.lean` | 13 (`Tables.lean:8-17`) | 34 + 8 stuck pairs | prototype + Lean |
| combinator search | `research/COMBINATOR_SEARCH_PLAN.md`, `research/combinator-search/` | A, B (binary), U, V (unary), E (eraser) | searched | Stage 1 done |

**Is any of these Lafont's combinators?** No.
- **Code:** tree-net's `Dn` is a δ-like copier and `Eps` is ε. `Dn·Sup` with equal labels annihilates, as
  in HVM (`rules.rs:337-346`, `rules.rs:363-369`). The other agents are tree-calculus specific.
- **Claim:** "evaluators/tree-net is its own interaction system of 14 core kinds … not built from γ, δ
  and ε. It reaches the combinators through Lafont's theorem … Gadgets for tree-net's own kinds would be
  the direct test, but they are not built" (`research/COMBINATOR_SEARCH_PLAN.md:227-232`).

### 2.2 tree-net: the alphabet and polarity

**Code** (`rules.rs:29-49`, port 0 is always principal):

```text
// Producers (emit at principal).
L,    // leaf △
S,    // stem (△ x): [p, child]
F,    // fork (△ x y): [p, left, right]
P,    // suspension (f a), inert until forced: [p, fn, arg]
Pair, // dispatch-arm pair ⟨fst, snd⟩: [p, fst, snd]
Sup,  // superposition &ℓ{a,b}, a in one universe and b in the other: [p, a, b]
// Consumers (consume at principal).
A,   // apply: [p(operator), arg, res]
T1,  // triage on a, arms as pair: [p(a), args⟨b,c⟩, res]
Sel, // second-level dispatch on z, arms as ⟨w,⟨x,b⟩⟩: [p(z), arms, res]
Unp, // unpair: [p(pair), o1, o2]
Dn,  // need-duplicator δ: [p(value), c1, c2]
Eps, // eraser ε: [p]
Nrm, // normalizer: [p, res]
// Inert.
Out, // result sink: [in]
```

- **Polarity.** Every wire joins one source to one sink. Sources are producer principals and consumer
  result ports (`evaluators/tree-net/crate/src/polarity.rs:1-6`, `is_source` at `:10-35`).
  `polarity::validate` is "The polarity lemma, checked over the whole ROM, movement agents included"
  (`polarity.rs:56-82`). It runs as a Rust test (`rom_is_polarized`).
- **Well-formedness.** `rules::validate` checks four things (`rules.rs:843-873`):
  - each rule's wiring is a perfect matching over the aux ports plus the fresh ports;
  - labels appear only on Dn/Sup;
  - there is at most one rule per pair and labels;
  - coverage of "the reachable consumer×producer plane".

  **Claim:** "Unlisted (consumer, producer) combinations are UNREACHABLE by construction … hitting one is
  an invariant violation and the engines panic loudly" (`rules.rs:261-265`). This is asserted, not proved.

### 2.3 How terms are compiled

**Code** (`evaluators/tree-net/crate/src/net.rs:52-70`): `build` maps a term to a producer tree.
- △ ↦ `L`
- △x ↦ `S` over x
- △xy ↦ `F`
- an application `f x` ↦ an inert suspension `P(f, x)`

`drive` (`net.rs:114-121`) attaches a `Nrm` to the root, with an `Out` after it. So reduction is
demand-driven from the root. `build_views` (`net.rs:72-100`) replaces code shapes by the six movement
agents (§2.5).

The reference semantics the ROM is tested against is the "independent oracle"
(`evaluators/tree-net/crate/src/oracle.rs:1-11`), quoted exactly:

```text
  apply(L, x)     = S x
  apply(S a, x)   = F a x
  apply(F a b, x) = triage(a, b, x)
  triage(L, b, c)      = b                                   (K)
  triage(S s, b, c)    = (s c)(b c)                          (S-rule, shares c)
  triage(F w x, b, c)  = c=L → w | c=S u → x u | c=F u v → (b u) v   (T2)
```

### 2.4 The 26-rule ROM, and how triage is realised

**Code, quoted exactly** (`rules.rs:266-335`). Notation: `X(k, i)` is port i of fresh agent k, `C(i)` is
the consumer's aux port i, and `Px(j)` is the producer's aux port j.

```rust
pub static RULES: &[Rule] = &[
    // ---- A: apply. apply(L,x)=Sx; apply(S a,x)=F a x; apply(F a b,x)=triage(a,⟨b,x⟩) ----
    Rule { consumer: A, producer: L, fresh: &[S],
        wires: &[(X(0, 1), C(1)), (X(0, 0), C(2))], ..PLAIN },
    Rule { consumer: A, producer: S, fresh: &[F],
        wires: &[(X(0, 1), Px(1)), (X(0, 2), C(1)), (X(0, 0), C(2))], ..PLAIN },
    Rule { consumer: A, producer: F, fresh: &[T1, Pair],
        wires: &[(X(0, 0), Px(1)), (X(1, 1), Px(2)), (X(1, 2), C(1)), (X(0, 1), X(1, 0)), (X(0, 2), C(2))], ..PLAIN },
    Rule { consumer: A, producer: P, fresh: &[A, A], // force (f a), then apply
        wires: &[(X(0, 0), Px(1)), (X(0, 1), Px(2)), (X(0, 2), X(1, 0)), (X(1, 1), C(1)), (X(1, 2), C(2))], ..PLAIN },
    // ---- T1: triage on a with args ⟨b,c⟩ ----
    // a=L (K): res ← b = fst, erase c = snd.
    Rule { consumer: T1, producer: L, fresh: &[Unp, Eps],
        wires: &[(X(0, 0), C(1)), (X(0, 1), C(2)), (X(0, 2), X(1, 0))], ..PLAIN },
    // a=S s: (s c)(b c), sharing c through Dn. fresh: unp, dn, a2(b side), a1(s side), a3.
    Rule { consumer: T1, producer: S, fresh: &[Unp, Dn, A, A, A],
        wires: &[(X(0, 0), C(1)), (X(0, 1), X(2, 0)), (X(0, 2), X(1, 0)),
                 (X(1, 1), X(2, 1)), (X(1, 2), X(3, 1)), (X(3, 0), Px(1)),
                 (X(2, 2), X(4, 1)), (X(3, 2), X(4, 0)), (X(4, 2), C(2))], ..PLAIN },
    // a=F w x: dispatch Sel on c with arms ⟨w,⟨x,b⟩⟩. fresh: unp, sel, p1(outer), p2(inner).
    Rule { consumer: T1, producer: F, fresh: &[Unp, Sel, Pair, Pair],
        wires: &[(X(0, 0), C(1)), (X(0, 1), X(3, 2)), (X(0, 2), X(1, 0)),
                 (X(1, 1), X(2, 0)), (X(2, 1), Px(1)), (X(2, 2), X(3, 0)),
                 (X(3, 1), Px(2)), (X(1, 2), C(2))], ..PLAIN },
    Rule { consumer: T1, producer: P, fresh: &[A, T1], // force, then re-dispatch
        wires: &[(X(0, 0), Px(1)), (X(0, 1), Px(2)), (X(0, 2), X(1, 0)), (X(1, 1), C(1)), (X(1, 2), C(2))], ..PLAIN },
    // ---- Sel: dispatch on z with arms ⟨w,⟨x,b⟩⟩ ----
    // z=L: res ← w = fst, erase ⟨x,b⟩ (Eps·Pair cascades).
    Rule { consumer: Sel, producer: L, fresh: &[Unp, Eps],
        wires: &[(X(0, 0), C(1)), (X(0, 1), C(2)), (X(0, 2), X(1, 0))], ..PLAIN },
    // z=S u: (x u); erase w and b. fresh: u1, u2, e1(w), e2(b), a.
    Rule { consumer: Sel, producer: S, fresh: &[Unp, Unp, Eps, Eps, A],
        wires: &[(X(0, 0), C(1)), (X(0, 1), X(2, 0)), (X(0, 2), X(1, 0)),
                 (X(1, 1), X(4, 0)), (X(1, 2), X(3, 0)), (X(4, 1), Px(1)), (X(4, 2), C(2))], ..PLAIN },
    // z=F u v: (b u) v; erase w and x. fresh: u1, u2, e1(w), e2(x), a1, a2.
    Rule { consumer: Sel, producer: F, fresh: &[Unp, Unp, Eps, Eps, A, A],
        wires: &[(X(0, 0), C(1)), (X(0, 1), X(2, 0)), (X(0, 2), X(1, 0)),
                 (X(1, 1), X(3, 0)), (X(1, 2), X(4, 0)), (X(4, 1), Px(1)),
                 (X(4, 2), X(5, 0)), (X(5, 1), Px(2)), (X(5, 2), C(2))], ..PLAIN },
    Rule { consumer: Sel, producer: P, fresh: &[A, Sel], // force, then re-dispatch
        wires: &[(X(0, 0), Px(1)), (X(0, 1), Px(2)), (X(0, 2), X(1, 0)), (X(1, 1), C(1)), (X(1, 2), C(2))], ..PLAIN },
    // ---- Unp: the destructor. Pure double fusion, zero fresh agents. ----
    Rule { consumer: Unp, producer: Pair, fresh: &[],
        wires: &[(C(1), Px(1)), (C(2), Px(2))], ..PLAIN },
    // ---- Dn: need-duplicator. The duplicators it makes keep its label. ----
    Rule { consumer: Dn, producer: L, fresh: &[L, L],
        wires: &[(X(0, 0), C(1)), (X(1, 0), C(2))], ..PLAIN },
    Rule { consumer: Dn, producer: S, fresh: &[Dn, S, S], labels: &[LC, L0, L0],
        wires: &[(X(0, 0), Px(1)), (X(0, 1), X(1, 1)), (X(0, 2), X(2, 1)), (X(1, 0), C(1)), (X(2, 0), C(2))], ..PLAIN },
    Rule { consumer: Dn, producer: F, fresh: &[Dn, Dn, F, F], labels: &[LC, LC, L0, L0],
        wires: &[(X(0, 0), Px(1)), (X(1, 0), Px(2)),
                 (X(0, 1), X(2, 1)), (X(1, 1), X(2, 2)), (X(0, 2), X(3, 1)), (X(1, 2), X(3, 2)),
                 (X(2, 0), C(1)), (X(3, 0), C(2))], ..PLAIN },
    Rule { consumer: Dn, producer: P, fresh: &[A, Dn], labels: &[L0, LC], // force once, copy the value
        wires: &[(X(0, 0), Px(1)), (X(0, 1), Px(2)), (X(0, 2), X(1, 0)), (X(1, 1), C(1)), (X(1, 2), C(2))], ..PLAIN },
    // ---- Eps: eraser (the death pulse) ----
    Rule { consumer: Eps, producer: L, fresh: &[], wires: &[], ..PLAIN },
    Rule { consumer: Eps, producer: S, fresh: &[Eps], wires: &[(X(0, 0), Px(1))], ..PLAIN },
    Rule { consumer: Eps, producer: F, fresh: &[Eps, Eps], wires: &[(X(0, 0), Px(1)), (X(1, 0), Px(2))], ..PLAIN },
    Rule { consumer: Eps, producer: P, fresh: &[Eps, Eps], wires: &[(X(0, 0), Px(1)), (X(1, 0), Px(2))], ..PLAIN },
    Rule { consumer: Eps, producer: Pair, fresh: &[Eps, Eps], wires: &[(X(0, 0), Px(1)), (X(1, 0), Px(2))], ..PLAIN },
    // ---- Nrm: drive to normal form ----
    Rule { consumer: Nrm, producer: L, fresh: &[L], wires: &[(X(0, 0), C(1))], ..PLAIN },
    Rule { consumer: Nrm, producer: S, fresh: &[Nrm, S],
        wires: &[(X(0, 0), Px(1)), (X(0, 1), X(1, 1)), (X(1, 0), C(1))], ..PLAIN },
    Rule { consumer: Nrm, producer: F, fresh: &[Nrm, Nrm, F],
        wires: &[(X(0, 0), Px(1)), (X(1, 0), Px(2)), (X(0, 1), X(2, 1)), (X(1, 1), X(2, 2)), (X(2, 0), C(1))], ..PLAIN },
    Rule { consumer: Nrm, producer: P, fresh: &[A, Nrm], // force, keep normalizing
        wires: &[(X(0, 0), Px(1)), (X(0, 1), Px(2)), (X(0, 2), X(1, 0)), (X(1, 1), C(1))], ..PLAIN },
];
```

**Interpretation: what the ROM does.**
- **Application.** `A·L` builds a stem and `A·S` builds a fork. `A·F` starts triage: a `T1` faces the
  fork's left child, with the pair ⟨right child, argument⟩.
- **Level 1, `T1`, on the left child a:**
  - `T1·L` is K. It unpairs and erases the argument.
  - `T1·S` is S. It shares the argument through one `Dn` and builds three applies.
  - `T1·F` starts level 2. A `Sel` faces the argument, with arms ⟨w, ⟨x, b⟩⟩.
- **Level 2, `Sel`, on the argument's shape:** it picks an arm and erases the other two. This takes two
  `Eps` and two `Unp`.
- **Laziness.** Every consumer meeting a suspension `P` first forces it (`·P` rules). `Eps·P` erases a
  suspension unevaluated.
- **Copying.** `Dn·P` forces once and copies the value. That is the call-by-need δⁿ of
  `tc-net.typ:349-375`.
- **Sources of erasure and copying.** Erasure comes only from K (`T1·L`) and the untaken arms
  (`Sel·*`). The only computational duplicator comes from `T1·S` (`tc-net.typ:594`;
  `research/LINEAR_TREE_NETS.md:137`).

**Superpositions** (`SUP_RULES`, `rules.rs:347-375`; doc comment `rules.rs:337-346`).
- **Claim:** "Superpositions, as in HVM's Interaction Calculus: whatever reads `&ℓ{a,b}` splits in two
  … A duplicator of label ℓ meeting `&ℓ{a,b}` hands a to its first copy and b to its second … any other
  label copies a and b and superposes the copies."
- **Code.** There are 8 rules: A, T1, Sel, Nrm and Eps against Sup; `Dn·Sup` when the labels are the same
  (pure wiring, no fresh agents); `Dn·Sup` when they differ (commutation: `Dn, Dn, Sup, Sup`); and
  `Dn·Pair`.
- Universes are classical and labelled. There are no amplitudes.

### 2.5 The other tables, briefly

- **Movement views** (`rules.rs:717-809`; `research/LINEAR_TREE_NETS.md` §4a). The six agents K, Sx, B,
  C, I, W each stand for a fixed tree shape.
  - **Claim:** "applying one is one rewrite, the tree's rules composed (A·F, T1, Unp·Pair) less the copy
    and erasure of an argument only one side reads" (`rules.rs:721-723`). Also "Each view rule equals
    the tree rules it replaces, composed, minus the copy and erasure of `c`" (`LINEAR_TREE_NETS.md:370-371`).
    This is tested by differentials, not proved.
- **Keeping history** (`RESID_RULES`, `rules.rs:410-531`). Each apply gets a fourth port, the residual.
  The doc table is quoted exactly (`rules.rs:415-425`):

  ```text
  △ z         = △z         residual △
  △x z        = △xz        residual △
  △△b c       = b          residual Rk(c)          = △△c
  △(△s)b c    = s c (b c)  residual Rs(j₁, j₂, j₃)  = △(△j₁)(△j₂j₃)
  △(△wx)b △   = w          residual Rt(△, x, b)    = △(△△x)b
  △(△wx)b △u  = x u        residual Rt(△j, w, b)   = △(△(△j)w)b
  △(△wx)b △uv = b u v      residual Rt(△j₁j₂, w, x) = △(△(△j₁j₂)w)x
  B f g c     = f (g c)    residual Rb(j₁, j₂)      = △(△j₁j₂)        B f g = △(△(△△f))g
  C f g c     = f c g      residual Rc(j₁, j₂)      = △(△(△j₁j₂))     C f g = △(△f)(△△g)
  ```

  - Running back uses `UA` (un-apply), `USel`, and `Mg` (merge two copies) (`rules.rs:427-430`).
  - "Moves that are not interactions finish the job (`Lattice::collect_resid`)" (`rules.rs:439-442`).
  - `Seam` is "A mark on a wire that reversible rewriting … leaves where a rule joins two wires into
    one" (`rules.rs:58-60`).
  - `FORGET_RULES` (`rules.rs:533-541`) erase what an apply dropped and leave `Hole`s.
- **Two-way programs** (`TWO_RULES`, `rules.rs:543-715`). The instruction table is quoted exactly
  (`rules.rs:547-557`):

  ```text
  | k | on a leaf | on a fork (a, b) |
  |---|---|---|
  | 0 | id | a; b |
  | 1 | swap: (u, v) ↔ (v, u) | (a \| b): (u, v) → (a u, b v) |
  | 2 | flip: (△, v) ↔ (△△, v) | cond(a, b): (t, y) → (t, a y) for a leaf t, else (t, b y) |
  | 3, 4 | assocl, assocr: (u, (v, w)) ↔ ((u, v), w) | loop(a), b kept as it is: x as (△△, x), then a while it gives (△, s), until (△△, y): y |
  | 5, 6 | uniti, unite: x ↔ (△, x) | |
  | 7, 8 | copy, merge: x ↔ (x, x), merge stuck on two different halves | |
  | 9, 10 | eval, uneval: (q, z) ↔ (q, q z), the program q handed back | |
  | 11, 12 | triage, untriage: △ ↔ (△, (△, △)), △t ↔ (△, (△△, t)), △ab ↔ (△△, (a, b)) | |
  | 13, 14 | s2f, f2s: △t ↔ (△, t) | |
  ```

  "A choice is a sum, as in James and Sabry's Π … `cond` is Π's ⊕, `flip` its swap, and `loop` its
  trace. Running back is running the inverse program forward" (`rules.rs:560-563`).

### 2.6 Rooted TC-Net (the paper design behind rust-ic-net)

`research/interaction-combinator/tc-net.typ` (last changed 26 Oct, `50b0d34`) states theorems in prose:
- **Theorem 1 (Weak-Head Simulation)** (`:539`), sketched.
- **Theorem 2 (Strong Confluence)** (`:554-558`). The proof argues from one principal port per agent and a
  functional table.
- **Theorem 3 (Reflection Invariance)** (`:568`): "Triage on a duplicated tree value produces the same
  result as triage on the original."
- **Theorem 4 (No Binding Oracle Required)** (`:578`).
- **Observation** (`:594`): "only T1 ⊗ S introduces a δ agent".
- **Proposition 5** (`:606`): structural duplication δˢ is not work-sharing.
- **Theorem 6 (At-most-once reduction)** (`:612`): "In a TC-Net in which every duplicator that can reach a
  suspended application is δⁿ, every P agent is dispatched at most once". Proof sketch only.
- **Corollary** (`:618`): "The tree-calculus analog of Lévy optimality … is achieved by plain call-by-need
  duplication".

The open questions (`:814-829`) include:
- "What remains open is the formalization: define redex families for tree calculus via labelled reduction
  à la Lévy, prove the at-most-once property coincides with family-optimality" (`:814`);
- "Copier Coherence … must prove the expected comonoid laws" (`:818`);
- "Typed TC-Net … linear tree values (consumed once, no δ needed)" (`:822`);
- "Categorical Semantics … a symmetric monoidal category with a retractive object" (`:828`).

§"The Linear Logic Perspective" (`:696-734`) reads TC-Net as "the fragment of MAELL … specialized to the
recursive Tree type", with Tree = 1 ⊕ Tree ⊕ (Tree ⊗ Tree) and triage as its eliminator.

## 3. The linear version of trees (question 2)

### 3.1 LTC V5: a 9-rule tree calculus where only K drops and only W copies

This is `research/linear-ic-net/tree-calculus/`, in Python only. "Design analysis with prototypes,
2026-11-06 to 2026-11-08. Nothing here is in an evaluator" (`research/linear-ic-net/README.md:3`).

**Code/Claim, quoted exactly** (`research/linear-ic-net/tree-calculus/README.md:3-16`):

> One node, △. A redex is △ a b x; the shape of a, plus one more node, picks the rule. Every rule
> eats exactly three △. Only K drops and only W copies; triage hands back the arms it didn't pick.

| rule | redex | result |
|---|---|---|
| I | △ △ △ x | x |
| K | △ △ (△ q) x | q |
| C | △ △ (△ q r) x | q x r |
| W | △ (△ △) b x | b x x |
| B | △ (△ (△ f)) b x | f (b x) |
| B′ | △ (△ (△ f g)) b x | f (g (b x)) |
| triage on a leaf | △ (△ c d) b △ | c d b |
| triage on a stem | △ (△ c d) b (△ u) | d c b u |
| triage on a fork | △ (△ c d) b (△ u v) | b c d u v |

- **Compilation** (`tree-calculus/README.md:18-20`) is bracket abstraction:
  - λx. x is I;
  - an unused x gives K M;
  - η;
  - "x only on the right gives B M (λx. N), and B M (B g r) merges to B′ M g r";
  - "x only on the left gives C (λx. M) N";
  - "x on both sides gives W (λx. λx′. M N′)".
- **Linear triage.** The chosen arm receives the unchosen arms, so nothing is dropped.
- **Claims, tested only.** On 2026-11-08 `final.py` reported (`tree-calculus/README.md:22-25`):
  - "left-linear, only K drops, only W copies, three △ per rule, no overlaps";
  - "11,997 runs in random rule order reach the same tree";
  - "3,000 random typed programs agree between a λ reference, TC and LTC";
  - "3,000 random linear programs never fire K or W";
  - "V5 does 0.47× TC's rewrites".
- **Size law.** "every LTC run asserts the size law (copied − dropped = 3·steps + |end| − |start|)"
  (`research/linear-ic-net/reversible/RESULTS.md:4-5`). Also "With no K, 3·steps = copied + |start| −
  |end|" (`RESULTS.md:11`).
- **Strategy independence.** "Linear programs (no K, no W): eager and normal-order take exactly the same
  number of steps" (`tree-calculus/strategy.py:1`).
- **Variants** (`tree-calculus/ltc_small.py:1-5`):
  - LTC8 has a stuck shape.
  - LTC7r has "No rule drops at all; only W copies … a relevant calculus … complete for λI-terms".
  - "exhaustive rule sets sum to 1, so their size is odd" (`ltc_small_bench.py:1`). This is a Kraft-sum
    argument.
- **Reversible programs in LTC** (`research/linear-ic-net/reversible/RESULTS.md`):
  - The best adder runs at 29.3 steps/bit, against 67 for ordinary LTC and 183 for TC (`RESULTS.md:16-24`).
  - Reversible NOT and CNOT cost 72 and Toffoli 162 (`:55-61`).
  - "Everything tried could be made drop-free; the limit is cost" (`:77`).
  - "No K doesn't make a program one-to-one: triage merges paths (carry, overflow), and that information
    survives only in the step history" (`:83-84`).

### 3.2 Reflective linear nets: a λ-calculus where variables are wires

**Claim** (`research/linear-ic-net/nets/DESIGN.md:3-5`): "A λ-calculus run as an interaction net, where
function bodies stay inert until called, so a single copy agent is enough. Programs can read any
function's code, including their own. Variables are wires, so there is no bracket abstraction and no
routing combinators."

**Why she left trees for this** (`DESIGN.md:17-28`, quoted): "A tree has no pointers, so every place an
argument goes has to be spelled out by routing nodes on the path from the root to that use: B for "goes
right", C for "goes left", W for "both"."

| n | term | net | 9-rule tree | tree calculus tree | 9-rule steps to apply |
|---|---|---|---|---|---|
| 4 | 14 | 14 | 72 | 165 | 19 |
| 8 | 26 | 26 | 282 | 965 | 85 |
| 16 | 50 | 50 | 1134 | 6533 | 361 |
| 32 | 98 | 98 | – | – | 1489 |

**Agents (Lean)** (`research/linear-ic-net/lean/Tables.lean:8-30`). Ports are listed principal first;
`.i`/`.o` is the polarity.

| kind | ports |
|---|---|
| `lam`, `Lam` | `[.o, .o, .i]` (p; x hands the argument to the uses, b takes the body) |
| `app` | `[.o, .i, .i]` |
| `var` | `[.o, .i]` |
| `rho` | `[.o]` (the reflection primitive) |
| `O` (running apply) | `[.i, .i, .o]` |
| `T` (thaw), `R` (reflect) | `[.i, .o]` |
| `sig`, `dupI` | `[.i, .o, .o]` |
| `dupO` | `[.o, .i, .i]` |
| `eraI` / `eraO` | `[.i]` / `[.o]` |

**Rule table, quoted exactly** (`DESIGN.md:57-71`):

| pair | result |
|---|---|
| `O ⋈ lam` | argument to x; body → `T` → result (run) |
| `O ⋈ Lam` | argument to x; body → result (open: the body comes back as code) |
| `O ⋈ rho` | argument → `R` → result |
| `T ⋈ app` | `O` with a `T` on the function part and one on the argument part |
| `T ⋈ var` | the use resolves to whatever s leads to, which is not thawed |
| `T ⋈ lam / Lam / rho` | the value itself (a function's body stays inert) |
| `R ⋈ lam / Lam` | λk1 k2 k3 k4. k1 k2 k3 k4 F, where F is the function as a `Lam` |
| `R ⋈ app` | λk1 k2 k3 k4. k2 k1 k3 k4 f a (f, a: the two parts, as code) |
| `R ⋈ var` | λk1 k2 k3 k4. k3 k1 k2 k4 w (w: the captured value) |
| `R ⋈ rho` | λk1 k2 k3 k4. k4 k1 k2 k3 |
| `sig ⋈ X`, `dup ⋈ X` | two copies of X; each auxiliary port of X gets a `dup` (the only copying) |
| `dup ⋈ dup` | annihilate: a–a, b–b |
| `era ⋈ X` | X goes; its auxiliary ports get erasers (the only dropping) |

- **The Lean table.** It has 34 rules (`Tables.lean:141-145`) and 8 deliberate stuck pairs
  (`Tables.lean:147-150`). The stuck-pair docstring says "running agents never face an out-facing copier
  or eraser (tested, not proven)".
- **Why one copier suffices** (`DESIGN.md:76-91`). This is "an argument sketch, not a proof": bodies are
  inert, code faces up, and "a copy only starts when a value reaches a `sig`". It is tested by tagging
  each `dup` with its copy id: "No annihilation ever joined two different copies" (`DESIGN.md:99`).
- **Polarity forced two copier orientations** (`lean/PATHWAY.md:37-40`): "copiers and erasers come in two
  orientations … The Python prototype only worked because its agents ignore polarity."
- **Limits** (`DESIGN.md:114-129`):
  - "Evaluation is weak (call by value, never under a binder)";
  - "Data is λ-encoded. There is no tree constructor";
  - "The reversible-programming discipline from the 9-rule work hasn't been tried here."
- **Cost claims** (`DESIGN.md:108-113`):
  - λx1…xn. k xn…x1 costs "4n + 1 interactions, against about 1.45·n² steps for the 9-rule calculus".
  - In `size size`, "95% of the 83,680 interactions are copies (36,496) and erasures (43,267)".

### 3.3 Two-way programs, Forget, residuals, flip

- **`iso.rs`** (`evaluators/rust-ic-strands/crate/src/iso.rs:1-17`). This is a calculus of bijections on
  trees:
  - rearrange by pattern (`Re`);
  - `Dup` ("whose inverse takes back a copy only from two equal halves");
  - `On`, `Seq`, `Case` ("symmetric first-match"), `Loop` (Janus-style), `Call`, `Eval`.

  `Iso::dagger` reads the inverse off the text (`:131-145`). "`Forget` throws a tree away: the one step
  that cannot be taken back" (`:13`). `Forget` is defined as "`F a t → a`: throw t away. The one step
  with no inverse" (`:121-122`).

  `bijection` (`:385-398`) is "A bijection given as two tree-calculus programs, f and its inverse g, run
  with nothing left over: F (F f g) x → F (F f g) (f x)". It is Bennett's construction, and "only fits if
  g (f x) is x".
- **`twoway.rs`** (`:1-12`). "a program is a tree, each of its instructions a bijection on trees … Running
  back is running the inverse program (`dagger`) forward." `Prog::dagger` (`:104-116`) reverses `Seq`
  and pairs the instructions 3↔4, 5↔6, …, 13↔14. The tree-level `dagger` (`:196-210`) does the same a
  node at a time.
- **Website two-way calculus** (`website/src/lib/evaluators/twoway/core.ts:1-6, 104-181`). Programs are
  trees read by shape. There are five moves, "swap, cross, sink, stem, unit; the first three are their
  own inverse". The forms are id, b†, seq, tri, map, fix/self and eval.
  `machine.ts:8-9`: "Flip turns a dot around and computes nothing … Undoing a move is flip, fire, flip."
- **`twoway-inet/net.ts:1-12`** (23 Oct, `1a47387`) runs the same programs as an interaction net of
  leaf/stem/fork agents with a pointer-reversing walker. "Flip turns a walker around without computing
  anything".
- **Linear two-way net** (`evaluators/rust-ic-linear-strands/README.md:3-20`; `lin/rules.ts:1-12`):
  - "a **linear net**: no agent is ever copied or erased";
  - "218 rules over 62 new kinds of agent, every one of at most 4 ports";
  - "every program node's principal port faces the run";
  - "Flip relabels single agents". `FLIP` maps each kind to a kind plus a port permutation
    (`lin/rules.ts:27`). For example, a root swaps ports 0 and 1 and its direction (`:47-50`).
  - "Recursion is unrolled before the run … laid out as a static circuit for this input; a self never
    reached is a `Gap`" (`README.md:15-17`).
  - **Tested:** `lin/check.mts` checks the rules against the interpreter, "and flipped after every round
    back to the net as loaded" (`README.md:23-24`).

### 3.4 Duplication and erasure across the systems

| system | copies | erases | linear? |
|---|---|---|---|
| tree-net ROM | `Dn` (made only by `T1·S` and `Dn·*`) | `Eps` (made by `T1·L`, `Sel·*`) | no; "only the S rule makes a duplicator" |
| keeping history | as tree-net; merges (`Mg`) undo copies | residuals replace drops; `Fg`/`Hole` forget | two-way with residual ports |
| two-way `TWO_RULES` | `copy` instruction; `merge` its partial inverse | none (no forget instruction) | bijective, partial |
| linear two-way net | none | none | linear; recursion unrolled per input |
| LTC V5 | only W | only K | linear except those two rules |
| reflective λ nets | only `sig`/`dupI`/`dupO` | only `eraI`/`eraO` | proved by `decide`: `only_copying_copies`, `only_erasing_drops` |

### 3.5 Memo and sharing

- **Claim.** "with call-by-need duplicators every application runs at most once (`tc-net.typ`
  Theorem 6); the problems optimal reduction solves … do not arise" (`research/LINEAR_TREE_NETS.md:189-193`).
- **Measured.** "31–37% of rewrites are duplicators, and 87–95% of those copy loaded code"
  (`LINEAR_TREE_NETS.md:85-86`).
- **Claim.** "In an interaction net it cannot be done locally. A value is met only at its principal port,
  by one wire, and meeting it consumes it" (`:57-59`), and "A type system cannot remove that; the table
  does" (`:459-463`).
- **Hash-consing.** Hash-consing frozen code would make copying O(1); it is "Not built"
  (`research/linear-ic-net/README.md:60-61`). `EVALUATOR.md:46-53` contrasts hash-consing (strategy 1,
  the tree reducer) with the materialised net (strategy 2).

### 3.6 The reversible-net search and the footprint law

`research/COMBINATOR_SEARCH_PLAN.md` (20–21 Oct).
- **The target.** "the smallest universal interaction system in which every rule is connected and
  clash-free *except the eraser's*" (`:105-109`). The search cites Salikhmetov's criterion (`:98-104`).
- **Stage 1 result** (`:175-185`): "No rule here can be reversible, and no system". Two rules with equal
  total aux ports always clash; a self-clash comes by gluing through σ. This was "Checked, not just
  argued" on 499,584 right sides. Hence "In an interaction net, a step cannot be undone from the net
  alone: something must say where the step happened" (`:186-189`).
- **The fallback: "undo with a footprint"** (`:190-195`).
- **The footprint law** (`:234-252`). Φ is the sum over agents of (aux ports − 1).
  - "A step can lower Φ only by splitting. If its right side has c parts, Φ falls by at most 2(c − 1)",
    with a short proof.
  - "footprint ≥ steps + half the shrinkage".
  - "Any gadget for γ or δ has Φ = 1 + 2w".
  - "Lafont's combinators meet that bound on every rule".
- **Next step proposed** (`:439-442`). A lattice with a fixed block schedule, where "the clock can be
  undone exactly when the rule is a bijection on a block".

## 4. Strands, lattice and hardware (question 3)

Nothing here changed since fe53c8a. Abbreviations:
- **SR**: `evaluators/rust-ic-strands/README.md`
- **LAT**: `…/crate/src/lattice.rs`
- **HW**: `…/hw/README.md`
- **TODO**: `…/hw/TODO.md`
- **RTL**: `research/RULES_TO_LATTICE.md`
- **RP**: `research/REVERSIBLE_PIPELINE.md`
- **ET**: `research/interaction-combinator/EMBEDDING_THEOREM.md`
- **SIC**: `research/interaction-combinator/SPATIAL_IC.md`

**The model (code and doc)** (SR:100-119; LAT:1-15).
- Sites form a 2D or 3D grid. Links carry up to L numbered strands: "Strand i of a link is one piece of
  wire seen from both of its sites".
- A site holds up to K agents and a switchboard (a pairing of the ends present). There are at most 8
  pairings, and "a move that would need a ninth pairing in a site does not happen".
- "Every move touches at most one 2×2 square of sites". The moves are:
  - **step**: an agent "eats the strand it walks along and drags its other wires one strand longer";
  - **exchange**;
  - **fold**: "a wire that leaves a site and comes straight back snaps shut";
  - **flip**: "a wire's corner turns to the other side of its square";
  - **rewrite**: "once a consumer and its producer meet … the rule fires inside a 2×2 square … If there
    is no room, nothing changes and the pair waits".
- `fire` is all-or-nothing (LAT:2102-2105).
- A rule must fit a block: "in practice at most 6 new agents and 3 ports (4 keeping history)"
  (RTL:115-120).
- The chip configuration is 3D, 8 layers, 2 agents per site, 4 strands per link (`chip()`, LAT:603-607).

**Scheduling.**
- **Metropolis acceptance** on an energy of wire tension, crowding and temperature. "Nothing schedules
  anything, and there are no rules against cycles" (SR:120-132).
- **Margolus blocks** (SR:231-243): "every clock the lattice is cut into 2×2×2 blocks at a random offset
  … Moves stay inside their block, so blocks never interfere".
- **The chip's randomness** is "a hash of the site's coordinates, the clock and the seed … The chip and
  the simulator agree bit for bit".
- **Fixed alternating offsets fail.** "no run finishes. Two agents diagonally across a block boundary are
  then never in one block" (SR:1831-1834).
- **Thermodynamic progress.**
  - The substrate (`phys=1`, SR:1486-1560) is "Bennett's Brownian computer". A rewrite goes forward with
    probability min(1, e^(ε/T)) and back with min(1, e^(−ε/T)). Heat is a ledger.
  - `thermo=1` (SR:1562-1680) runs with no clock and no blocks. "Every move is proposed as often as its
    reverse"; each site has a Creutz demon. "The ledger is exact … (`energy_kept`)" (SR:1592-1595).
  - SR:1668-1673 lists what is still open: "An undo is not the exact reverse of a rewrite … Nothing yet
    checks the time spent in each state against exact enumeration on a tiny lattice, or the fluctuation
    theorems."
  - RP:30-38 says the same: "Metropolis acceptance and "try a move, else do nothing" map two states to
    one". The target is "a schedule under which each clock is a bijection".

**Claimed properties and their status.**

| claim | wording and location | status |
|---|---|---|
| lattice = abstract net | "Every rewrite and every collection is replayed on the abstract net … compared … wire by wire" (SR:162-164); `check_projection` (LAT:1489-1513) | tested at runtime |
| strong confluence | "Each agent has one principal port, so active pairs never overlap … the net is strongly confluent" (RTL:84-86); `tc-net.typ:554` | prose, for the abstract net only |
| determinism | "a run repeats exactly from any state of it" (SR:81-83); chip = simulator bit for bit (HW:3-6, ~680k vectors, HW:17-19) | tested |
| no stuck pairs | "Every consumer that reads a duplicator also has rules for whatever the duplicator itself would have read, so no pair without a rule can appear" (SR:144-146) | asserted |
| liveness | not claimed: 2D jams (SR:291-299); "A liveness argument for the tension layer … Still open" (SIC:863) | open |
| cost | "Clocks ≈ 23·D + 0.7·W … fits all 304 adder runs to ×1.2" (SR:706-710) | empirical fit |
| superpositions | "1.0–1.2× the clocks of the longer universe alone" (SR:832-834); the answer equals the oracle "exactly when every universe agrees" (SR:779-781); caveat on non-termination (SR:853-860) | tested |
| reversibility | `rev.rs` runs "come back to the loaded net exactly" (SR:1284-1286); going back costs 10–12× (SR:1549-1551) | tested, measured |
| embedding (other substrate) | ET:171-179: projection is a bisimulation up to transport; ET:39-40 polarity lemma; ET:240-245 created-short lemma; ET:284-287 Ω(s^{3/2}) 2D transport for duplication | prose; ET:300-314 marks §§1,2,5,6 "proven"; it is about Rooted TC-Net, not tree-net |

**The chip** (HW, TODO). It is Verilog: `strands_block.v`, `strands_stages.v`, `strands_lattice.v`,
plus generated tables. One 2×2×2 block unit synthesises to 87k standard cells, 0.96 mm², on IHP SG13G2
130 nm, and meets timing at 50 ns (HW:17-22). It is not done:
- detailed routing has 160–190k violations (TODO:6-16);
- antenna repair does not converge (TODO:36-42);
- LVS/DRC has never run clean (TODO:50-51);
- the lattice around the units is not laid out (TODO:56-58).

**Cost of the linear lattice** (`research/SIGNAL_FABRIC.md:11-20`): it "moves data as matter", at about
2,800× the energy and 60–6,000× the time of standard cells.

## 5. Direction of travel (question 4)

**Timeline** (commit dates, `git log --since=2026-10-14`):

| dates | commits | thread |
|---|---|---|
| 14–17 Oct | `76d15fa`, `c9aef32`, `4a7bdf0`, `a93bd99`, `53a1ac5` | lattice keeps history (`resid=1`), forgetting with holes, two-way programs on the lattice and GPU |
| 17 Oct | `3b2ec7f`, `a8c0b2e` | `LOB_AND_CURRY.md`; claims as witness-vs-challenge tests |
| 18–19 Oct | `b81537b`, `c5ca88c`, `ddecbd7`, `9ee3709` | tree-net gets its own crate; two-way programs run there and back on the substrate; `thermo=1` with local fuel |
| 19–20 Oct | `7808d10`, `369587a`, `9c6999d` | website: "two-way programs as a reversible tree calculus" |
| 20–21 Oct | `d39d61d`, `a92dcfa`, `f9c6932` | reversible combinator-net search, Stage 1, footprint law |
| 23 Oct | `1a47387` | "the two-way programs run as an interaction net" |
| 1 Nov | `11d54f5`, `8dc9a9d` | `rust-ic-linear-strands`; signal fabric notes |
| 4–9 Nov | `c6aa599`, `95d6bfb` | claim/confirmer/types layer |
| **9 Nov** | **`496d220`** | **LTC, reflective linear nets, Lean** |
| 11 Nov | `26e2509` | Vine/Ivy/IVM survey |

**Her stated reasons for nets** (`research/COMBINATOR_SEARCH_PLAN.md:46-85`, "Why nets, and not functions
from a tree pair to a tree pair"). The table there, quoted in part:

| need | a pair of trees | a net |
|---|---|---|
| where the run is | a cursor: frames, lids, marks | the wires: work happens wherever two principal ports meet |
| sending a result somewhere | rearranging it there, a level at a time | a wire, already there |
| order independence | a schedule, or critical-pair analysis of overlapping patterns | free: one rule per active pair, and active pairs never overlap |
| does a rule lose information | depends on the rest of the tree | decided per rule, from the rule alone (§3) |
| running on the lattice | compiled to agents first (the strand lattice's tree-net) | native |

Then: "A tree is a net of leaf, stem and fork agents … so tree programs remain one encoding among
others, and the two-way calculus a program style on top" (`:83-85`).

**Top-level docs.**
- `OUTLINE.md:40-46` (4 Nov), goal 3, is "Better theories / models of optimal execution": "self-
  reconfiguring chips … investigating cellular automata-based reduction ideas … (actively researching
  reversible / linear substrates)".
- `GOALS.md` sets the overall aim, program synthesis from specs; it does not mention nets.
- `AGENTS.md` (= `CLAUDE.md`) gives process rules only. It says to land no features without a
  go-ahead (`:15`), and that "most `md` files should eventually be deleted once implemented" (`:9`).
- `README.md:145` and `EVALUATOR.md:41-60` describe `rust-ic-net` and strands. `EVALUATOR.md:58` relies
  on "confluence (tc-net.typ Theorem 2)" for schedule-invariance.

**Other research notes.**
- **Löb.** `research/LOB_AND_CURRY.md` (17 Oct) is about the claim layer, not nets. "in a reflective
  calculus Löb's theorem reads: **no total tree turns a claim of termination into the terminated value**"
  (`:161-163`). Checker soundness is "proved once per rule by hand, and those five rules are the floor"
  (`:38-40`). Its conjecture (`:263-287`) is resolved there: a sound total checker's accepted claims
  never refute, "for the checkers disp builds, by a proof outside the stream".
- **Topos.** It appears only in passing (`research/THE_NATURE_OF_ABSTRACTION.typ:88`).
- **Category theory.** Only `tc-net.typ:828` raises it, as an open question.

**Formal or mechanized proofs in disp.**
- `research/linear-ic-net/lean/` is the only proof-assistant code. The `.v` files under `hw/rtl` are
  Verilog. There is no Coq, Agda or Isabelle.
- It is not built in disp's CI: `.github/workflows/` has no Lean step. I did not build it.
- Its toolchain is `leanprover/lean4:v4.34.0`, with `"packages": []` and `precompileModules = true`.
- Trust, per PATHWAY.md:107-108: "The tier-3 theorems depend only on Lean's three standard axioms …
  no `sorry`, no `native_decide`. The ones in `Checked.lean` add `native_decide`'s trust in the compiler."
- Everything else is prose: `tc-net.typ` Theorems 1–6 and `EMBEDDING_THEOREM.md`.

The key Lean statements, verified by me against the source:

```lean
-- Net.lean:732-734
theorem strong_confluence (hdet : Deterministic T) (hpo : PrincipalsOpposite S T) {N N1 N2 : Net K}
    (hinv : N.Involutive) (hfr : N.Fresh) (h1 : Step S T N N1) (h2 : Step S T N N2) :
    N1 = N2 ∨ ∃ M, Step S T N1 M ∧ Step S T N2 M
-- Runs.lean:545-548  "Every run has the same length"
theorem Path.bound (pres : ∀ a b, G a → R a b → G b) (dia : Diamond R G) {m : Nat} {a c : α}
    (hq : Path R m a c) : ∀ {n b}, G a → Path R n a b → (∀ d, ¬ R b d) → m ≤ n ∧ Path R (n - m) c b
-- Runner.lean:273-277
theorem every_order_answers {t : Tm} {fuel : Nat} {v : Tm} (hok : (loadB t).1.ok = true)
    (hc : checkWith gtable fuel t = true) (he : eval fuel t = .value v) :
    (∃ k, ∀ m M, Path (Move sig gtable (· = (loadB t).2)) m (start t).net M → m ≤ k) ∧
    (∀ M, ProgRuns t (start t).net M → Finished sig gtable (· = (loadB t).2) M →
      (M.mate ((loadB t).2, 0)).bind (readback 10000 M []) = some v)
-- Checked.lean:57 (native_decide underneath), and :72 `outcomeCounts 9 = (9418, 0, 1)`
theorem rln_every_order {t : Tm} (ht : t ∈ upTo 9) {v : Tm} (he : eval 300 t = .value v) : …
```

Other proved names, per `PATHWAY.md:64-82` and the fork's read of the files:

| tier | names |
|---|---|
| tier 1, by `decide` (`Tables.lean:157-225`) | `wellFormed`, `polarized`, `deterministic`, `covered`, `stuck_has_no_rule`, `code_faces_up`, `only_erasing_drops`, `only_copying_copies`, `readable`, `copy_forced`, `erase_forced`; flawed designs rejected by `merged_sharer_conflicts`, `one_way_copier_breaks_polarity` |
| tier 2 | `Tm.agents_le_twice` (`Size.lean:66`) |
| tier 3 | `fire_polarized`, `unfwd_polarized`, `active_unique`, `fire_comm`, `RunOk.confluent_runs`, `RunOk.unique_result`, `fire_unfwd`, `unfwd_comm`, `RunOk.move_diamond`, `RunOk.finished_unique`, `Build.ok_good`, `runner_decides` |

**Agents are named by their parents.** A step makes agents `made a b k`, "so names never clash and two
steps on different pairs make the same names in either order" (`PATHWAY.md:58-60`). `Net.Tidy` is "no
agent's name is within another's" (`Runs.lean:43`).

**Open in her own catalogue** (`PATHWAY.md:47-52, 110-119`):
- "compiled nets satisfy tier 1's invariants" ("not yet: needs nets as data");
- "reflection views are injective" ("should be easy");
- "the term-level evaluator is deterministic, and views round-trip";
- "simulation as a theorem";
- "a single unlabeled copier with reduction inside function bodies gives wrong answers";
- "trees need superlinear size where nets need linear" ("research");
- "fewest agent kinds".

Her suggested next step (`PATHWAY.md:123-125`): "Encode the tree-net's table
(`evaluators/tree-net/crate/src/rules.rs`) in the same framework; that mechanizes the polarity lemma the
repo proves by hand."

**Interpretation of the trajectory.** Two threads run in parallel.
- **The type/claim layer.** It has most of the commits.
- **The substrate.** It went through five stages:
  1. a tree-calculus net (TC-Net, August);
  2. wires on a lattice, and a chip (September–October);
  3. reversibility: history, two-way programs, thermodynamics (mid-October);
  4. a reversible-net search that showed "a step cannot be undone from the net alone" (20–21 October);
  5. a linear net for two-way programs (1 November), then the linear λ-nets with Lean (9 November).

The latest substrate design drops tree constructors as primitives. Trees survive as LTC (term
rewriting) and as an encoding. Zya's own open items say three pieces have not yet been joined:
- the "linear version of trees" (LTC);
- the reversible discipline (`reversible/`);
- the nets.

"The reversible discipline from `reversible/` hasn't been tried in the nets"
(`research/linear-ic-net/README.md:62`).

## 6. Candidate theorems (question 5)

Each row gives Zya's statement, its status in disp, and what our repo already has. "Ours" is judged from
the `TreeCalculus/Nets.lean` header and `docs/notes/quantum-tree-calculus.md`. Difficulty is my guess.

### 6.1 Top five

1. **tree-net's ROM is well formed, polarized, deterministic and covered, and no unlisted pair is
   reachable.**
   - Zya:
     - "the polarity lemma, checked over the whole ROM" (`polarity.rs:56-57`);
     - "Unlisted (consumer, producer) combinations are UNREACHABLE by construction" (`rules.rs:261-263`);
     - "no pair without a rule can appear" (SR:144-146);
     - "Encode the tree-net's table … that mechanizes the polarity lemma the repo proves by hand"
       (`PATHWAY.md:123-125`);
     - "In any net reachable from the encoding of a tree-calculus term … every wire connects exactly one
       out-port to one in-port" (ET:39-40, for Rooted TC-Net).
   - Status: Rust tests (`rom_is_polarized`, `rom_is_well_formed`); prose (ET).
   - Ours: nothing. `Nets.lean` is δ/ε only, and polarized by construction.
   - Difficulty: tier 1 is easy (`decide` over 26 + 8 rules). The reachability invariant is moderate.
     The `Dn·Sup` label-dependent pair needs labels in the kinds.
   - Payoff: with her generic tier-3 theorems (or ours), this gives schedule-independence of disp's
     production net, which `EVALUATOR.md:58` currently takes from prose.
2. **The tree-net ROM simulates the oracle.**
   - Zya: Theorem 1 (Weak-Head Simulation) (`tc-net.typ:539`): "if t →* v to a weak-head constructor form,
     then E connected to the … encoding of t reduces to the encoding of v". For tree-net the oracle is
     `oracle.rs:6-11`, and the semantics are "checked by `tests/stage1.rs`" (`rules.rs:25-26`). For her
     λ nets, "Simulation for all programs, as a proof, is open" (`research/linear-ic-net/README.md:59`).
   - Status: prose sketch; differential tests.
   - Ours: `Nets.lean` explicitly does not do this: "Not proved: anything about disp's reducer". `EvalI`
     only connects the cost model to δ interactions.
   - Difficulty: hard but central. Combined with item 1 it gives "every order of interactions reads back
     the tree-calculus normal form".
3. **At-most-once reduction and the sharing cost.**
   - Zya:
     - Theorem 6 (`tc-net.typ:612`): "every P agent is dispatched at most once";
     - "Only the S rule makes a duplicator" (`tc-net.typ:594`; `LINEAR_TREE_NETS.md:137`);
     - "what remains open is the formalization: define redex families … prove the at-most-once property
       coincides with family-optimality" (`tc-net.typ:814`);
     - "Copier Coherence … must prove the expected comonoid laws" (`:818`).
   - Status: proof sketch.
   - Ours: partly.
     - `Nets.lean` proves exact δ costs: `copy_tree` (size-s copy in exactly s interactions),
       `short_sound`, and `EvalI` (the essential-copy cost of `EvalW`).
     - `Optimal.lean` treats the memo.
     - `copy_tree` is essentially Theorem 3 (Reflection Invariance) for the δ fragment.
   - Difficulty: moderate. Here our cost model and her net meet.
4. **LTC V5 is confluent; it obeys the size law; linear programs have strategy-independent step counts.**
   - Zya:
     - "left-linear, only K drops, only W copies, three △ per rule, no overlaps"
       (`tree-calculus/README.md:22-23`);
     - "copied − dropped = 3·steps + |end| − |start|" (`reversible/RESULTS.md:5`);
     - "Linear programs (no K, no W): eager and normal-order take exactly the same number of steps"
       (`tree-calculus/strategy.py:1`);
     - "exhaustive rule sets sum to 1, so their size is odd" (`ltc_small_bench.py:1`);
     - "3,000 random typed programs agree between a λ reference, TC and LTC" (compiler correctness).
   - Status: Python tests only.
   - Ours: nothing for LTC. Our tree-calculus confluence and step-count machinery is the template, and
     `at2_rules_odd` (`RevAtom2`, "odd rule counts ≥ 3") is a cousin of the Kraft-sum parity.
   - Difficulty: easy to moderate. Confluence follows from orthogonality. The size law is a per-rule
     check plus induction. Strategy independence follows from the size law when K and W are absent.
5. **Two-way programs: `dagger` is an involution, and running `dagger p` inverts `p`. Flip is an
   involutive relabelling.**
   - Zya:
     - "Running back is running the inverse program (`dagger`) forward" (`twoway.rs:3`; `rules.rs:562-563`);
     - "From 3 on, instructions pair up as each other's inverses … swap and flip are their own"
       (`rules.rs:559-560`);
     - "Undoing a move is flip, fire, flip" (`twoway/machine.ts:9`);
     - linear net: "flipped after every round back to the net as loaded" (`rust-ic-linear-strands/README.md:24`);
     - `bijection` "only fits if g (f x) is x" (`iso.rs:385-387`).
   - Status: tests.
   - Ours: for our own reversible tree calculus, not disp's instruction set: `rtcRev_rtcRev`,
     `rtcRun_rev_iff` and `rtc_contract` (`RevTCCore`); `RevDagger` (reversal is a program).
   - Difficulty: easy at the level of `Prog`, moderate for the tree-coded `dagger` and the lattice FLIP.

### 6.2 Further candidates

| # | statement (Zya's words) | where | disp status | ours |
|---|---|---|---|---|
| 6 | generic strong confluence; unique result; "every run has the same length" | `Net.lean:732`, `Moves.lean:313`, `Runs.lean:545` | **proved in Lean** | `Nets.lean` `diamond`, `Steps.confluent`, `Steps.unique` for δ/ε (WF = antichain of path names) |
| 7 | footprint law: "A step can lower Φ only by splitting … at most 2(c − 1)"; "footprint ≥ steps + half the shrinkage"; "Any gadget for γ or δ has Φ = 1 + 2w" | `COMBINATOR_SEARCH_PLAN.md:234-252` | paper proof; checked on 5,385 right sides | none (our `Footprint.lean` is unrelated: reads of unknowns) |
| 8 | "No rule here can be reversible": equal aux totals clash; self-clash through σ unless the right side is symmetric | `COMBINATOR_SEARCH_PLAN.md:175-185` | cites Salikhmetov Prop. 7; checked on 499,584 | none |
| 9 | "compiled nets satisfy tier 1's invariants"; "reflection views are injective"; "the term-level evaluator is deterministic, and views round-trip" | `PATHWAY.md:50-52` | open ("should be easy") | none |
| 10 | one copier suffices when bodies are inert ("argument sketch, not a proof"); "running agents never face an out-facing copier or eraser (tested, not proven)" | `DESIGN.md:76-91`; `Tables.lean:147-148` | sketch, tested | none |
| 11 | each movement-view rule "equals the tree rules it replaces, composed, minus the copy and erasure of `c`" | `LINEAR_TREE_NETS.md:370-371` | differential tests | none |
| 12 | lattice projection: "Every substrate micro-step … projects under ρ to either identity … or exactly one abstract interaction"; created-short lemma; `I(final) = I(initial) + insertions − eliminations ≥ 0` | ET:171-179, 225-245; `rules.rs:16-18` | prose "proven" for Rooted TC-Net; runtime check for strands | none |
| 13 | a block-partitioned clock is a bijection iff each block map is; Metropolis and "try a move, else do nothing" "map two states to one"; fixed alternating offsets never put diagonal neighbours in one block | RP:34-36, 247-249; SR:1831-1834 | asserted / observed | the quantum note §5.2 uses the first (Schumacher–Werner form) as design, unproved |
| 14 | symmetric proposals + state energy ⇒ Boltzmann stationary; demons conserve energy exactly | SR:1568-1595, 1672-1673 | open (no check) | none |
| 15 | superposition soundness: the collapsed answer equals the oracle "exactly when every universe agrees", failing under non-termination | SR:779-781, 853-860 | tested | the quantum note treats `SUP_RULES` as not needed (amplitudes replace labels) |
| 16 | "trees need superlinear size where nets need linear (the λx1…xn. xn…x1 family)"; 4n + 1 interactions vs ~1.45n² | `PATHWAY.md:118`; `DESIGN.md:108` | measured; lower bound "would be research" | none |
| 17 | "duplicating a size-s subnet and separating the two copies costs Ω(s^{3/2}) transport in 2D" | ET:284-287 | sketched | none |
| 18 | "No K doesn't make a program one-to-one: triage merges paths" (non-injectivity of drop-free LTC); "non-K steps rebuilt exactly from result and rule name" (`final.py:63`) | `reversible/RESULTS.md:83-84` | tested | `hist_needs_rules` (`Reversible`) has the same flavour for our calculus |

## 7. Interpretation: how this meets our Lean

- **Same idea, two developments.** Both avoid renaming problems by naming agents after their parents:
  - ours uses paths `n ++ [b]` with an antichain `WF`;
  - hers uses `made a b k` with `Tidy`.

  Both get commuting interactions as equal nets, not nets up to isomorphism.
  - **Hers** is generic over any table, has forwarders for wire-joining rules, and proves equal run
    lengths for any diamond relation (`Path.bound`).
  - **Ours** is the δ/ε fragment on trees, with exact interaction counts tied to `EvalW`.

  Both are core Lean 4.34 (hers v4.34.0, ours v4.34.1) without Mathlib, so a shared framework is cheap
  to try.
- **The natural joint target is item 1 plus item 2:** tree-net's ROM in a rule-table framework, then
  simulation of `oracle.rs`. That is exactly the step Zya lists next. It would also give the first
  mechanized check of `tc-net.typ` Theorem 2 as disp actually uses it.
- **For the "linear version of trees", LTC (item 4) is the cleanest target.** It is a 9-rule orthogonal
  term-rewriting system on one constructor, with an exact size law. It is also the only place where
  disp's linear design is still a tree calculus.
- **Caveats.**
  - Her λ nets are weak (never under a binder), and her per-program correctness is `native_decide` up to
    size 9.
  - The strand lattice's properties are tested, not proved, and liveness is open by her own account.
  - Nothing in disp covers amplitudes. `SUP_RULES` are classical labelled universes.

## Sources read

- **Repository:** `README.md`, `AGENTS.md` (= `CLAUDE.md`), `GOALS.md`, `OUTLINE.md`, `EVALUATOR.md`.
- **Evaluators:**
  - `evaluators/tree-net/crate/src/{rules,polarity,net,oracle}.rs`;
  - `evaluators/rust-ic-strands/crate/src/{iso,twoway}.rs`;
  - `evaluators/rust-ic-strands/README.md` and `hw/README.md`, `hw/TODO.md`;
  - `evaluators/rust-ic-linear-strands/README.md`, `lin/rules.ts`, `tree-net/src/lin.rs`;
  - `evaluators/rust-ic-net/crate/src/reduce.rs`.
- **Website:** `website/src/lib/evaluators/{twoway/core.ts,twoway/machine.ts,twoway-inet/net.ts,twoway-compiled/net.ts}`.
- **Linear nets and Lean:**
  - `research/linear-ic-net/` (README, `lean/*.lean`, `lean/PATHWAY.md`, `nets/DESIGN.md`,
    `reversible/RESULTS.md`, `tree-calculus/README.md`);
  - `research/LINEAR_TREE_NETS.md`.
- **Other research:**
  - `research/interaction-combinator/{tc-net.typ,EMBEDDING_THEOREM.md,SPATIAL_IC.md}`;
  - `research/{COMBINATOR_SEARCH_PLAN,RULES_TO_LATTICE,REVERSIBLE_PIPELINE,LOB_AND_CURRY,SIGNAL_FABRIC}.md`;
  - `research/awesome-langs/vine.md`.
- **Line references** in §4 and some in §§3.2 and 5 come from a delegated read. I spot-checked
  SR:100-146, 231-243, 832-834, 1592-1595 and 1668-1673, HW:3-6, RTL:84-86, RP:30-38,
  `LINEAR_TREE_NETS.md` and the Lean statements quoted above.

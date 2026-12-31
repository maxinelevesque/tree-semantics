# Related-work notes

Searched 9 October 2026 for the preprint. Labels: **(A)** confirmed from the
source itself (arXiv abstract page, Crossref record via `api.crossref.org`,
publisher or author page, or extracted PDF text); **(B)** seen only in a
citation, summary or recollection; **(C)** could not be found or retrieved.
DBLP, ACM DL, ScienceDirect, JSTOR, Springer and zbMATH pages refused
automated fetches; Crossref, arXiv, GitHub and author pages worked. The
search was run by the AI model and its key findings were re-checked by hand
where marked.

## 1. Tree calculus and SF-calculus

- Jay, *Reflective Programs in Tree Calculus* (2021), repo
  `barry-jay-personal/tree-calculus` with Coq proofs (A). Original three rules
  read in the book PDF (pp. 5, 28, 80) and in `Reflective_Programs.txt` (A,
  by hand).
- Jay, "Typed Program Analysis without Encodings", PEPM 2025, 54–65,
  doi:10.1145/3704253.3706138 (A: Crossref; PDF read from
  `barry-jay-personal/typed_tree_calculus`). Uses the triage rules. Curry-style
  type assignment with subtyping; every program has a canonical type; a
  breadth-first self-interpreter is typed; proofs in Coq. **No categorical,
  denotational or realizability content.** Not the same system as the typed
  calculus of the preprint; no overlap in results.
- Jay and Bader, "Simple Types for Polymorphic Functions", arXiv:2604.12194
  (14 Apr 2026) (A: arXiv). Combinators have at most one type, polymorphism
  revealed by application. Syntactic.
- Jay, "Intensional computation with higher-order functions", TCS 768 (2019)
  76–90 (A: Crossref; abstract C).
- Jay and Vergara, arXiv:1410.7103 (A: abstract read); JLAMP 87 (2017) 1–3 (A).
- Jay and Given-Wilson, JSL 76(3) (2011) 807–826 (A: Cambridge abstract):
  structure completeness, definable structural equality. **Author order: Jay,
  Given-Wilson.**
- Rowe, "Encoding the Factorisation Calculus", EPTCS 190 (2015) 76–90,
  arXiv:1508.06713 (A): encoding of SF into λ preserving reduction and strong
  normalisation.
- Lester, "Control Flow Analysis for SF Combinator Calculus", EPTCS 199
  (2015), arXiv:1512.03861 (A). Given-Wilson, "Expressiveness via
  Intensionality and Concurrency", ICTAC 2014, arXiv:1404.0956 (A).
- Jay's blog (A): `2025-01-02-semantics.md` sketches a category with natural
  numbers as objects and tuples of trees as arrows, "expected to be
  cartesian-closed", and declines to pursue it; `2024-12-12` on the two rule
  sets; `2025-03-17-unique_types`. **No model, semantics or realizability
  content anywhere.**
- treecalcul.us (A): specification, quick start, implementation, live demos,
  about. No typed-tree-calculus page; triage rules credited to Bader.
- **Categorical, denotational or realizability semantics of tree calculus or
  SF-calculus: (C) none found**, in standard and extended searches.

## 2. Code modality and intensionality

- Kavvos, "On the Semantics of Intensionality", FoSSaCS 2017, LNCS 10203,
  550–566, doi:10.1007/978-3-662-54458-7_32, arXiv:1602.01365 (A).
  P-categories (PER on hom-sets), exposures (near-functors not respecting the
  PER), Gödel numbering as leading example.
- Kavvos, DPhil thesis, arXiv:1712.09302 (A: TOC and chapters read). Comonadic
  exposures (evaluator ε : Q ⇒ Id, quoter δ : Q ⇒ Q²), "the analogue of
  product-preserving comonads in the categorical semantics of S4"; Thm 40: for
  any PCA an exposure □ on Asm(A) with |□X| = {(x, a) | a realizes x}; weakly
  cartesian closed exposures with η dropped on purpose; in Asm(K₁) the Löb
  rule is the type of Kleene's second recursion theorem. **Closest prior work;
  over arbitrary PCAs; no tripos/topos, no exact completion; the laws,
  abstraction theorem and projective-cover reading in the preprint are not
  there.**
- Weak CCCs: Hayashi, TCS 41 (1985) 95–104 (A); Martini, MSCS 2(3) (1992)
  327–357 (A): type-free models of non-extensional calculi are reflexive
  objects in weak CCCs. Hoofman 1993, Jacobs 1991 (B/C).

## 3. Realizability

Records (A: Crossref): Hyland 1982 (Brouwer Centenary, Studies in Logic 110,
165–216); HJP 1980 (MPCPS 88(2) 205–232); Pitts 2002 (MSCS 12(3) 265–279);
HRR 1990 (Proc. LMS s3-60(1) 1–36); Robinson–Rosolini 1990 (JSL 55(2)
678–699); Carboni–Freyd–Scedrov 1988 (LNCS 298, 23–42); Carboni–Celia Magno
1982 (J. Austral. Math. Soc. A 33(3) 295–301); Carboni 1995; Carboni–Vitale
1998; Carboni–Rosolini 2000; Menni 2003 (JPAA 177(3) 287–301); Frey 2019
(JPAA 223(5) 2000–2014, arXiv:1404.6997); van Oosten 2008 (Studies in Logic
152); van Oosten 1999 (Models and Computability, 389–406).
What RR90/CFS88 state about partitioned assemblies: (B), via Frey 2019's
introduction and nLab; the preprint cites them for the result without
quoting. Abstract of Carboni–Celia Magno: (C).

Applicative morphisms: Longley thesis ECS-LFCS-95-332 (A: LFCS page);
Longley MSCS 24(2) 2014 (A); Longley–Normann 2015 (A: record; content B);
Johnstone–Robinson, MPCPS 105(1) (1989) 1–3 (A: record; which toposes are
separated: C). Turing categories: Cockett–Hofstra APAL 156 (2008) (A);
Hofstra MPCPS 141(2) (2006) (A); Cockett–Hofstra–Hrubeš ENTCS 308 (2014) (A).
Realizability over term models / decidable-equality PCAs: (C).

## 4. Mechanizations

- **Chhabra, `rahulc29/realizability` (Cubical Agda)** (A: repo and docs):
  assemblies with finite limits and cartesian closure, modest sets ≅ PERs
  (arXiv:2411.08421, A), internal logic of the realizability tripos, the
  realizability topos with terminal object, binary products, equalizers and
  subobject classifier. Over a **total** combinatory algebra. No power
  objects, exponentials, exact completion or effective-topos instance.
  **Prior mechanized realizability topos; our claims must say "first in
  Lean" and "first over a partial combinatory algebra, with exponentials and
  power objects", not "first".**
- Bauer, `andrejbauer/partial-combinatory-algebras` (Lean 4): PCAs only (A).
- 1Lab `Realisability.PCA` (Agda) (A). Rocq: number realizability for HA,
  classical realizability (A); none with assemblies or toposes. Isabelle: (C).
- Mathlib at the pinned revision (A, by hand): `Subobject.Classifier`,
  `HasSubobjectClassifier`; no elementary topos, power objects, PCA or
  realizability. Mathlib master `Topos/` has only `Sheaf.lean`.
- Tian–Norrish, "Mechanising Böhm Trees and λη-Completeness", ITP 2025,
  LIPIcs 352, 28:1–28:18 (A): the comparison for a mechanized maximal theory.
- Tree calculus: only Jay's Coq proofs (A).

## 5. Lambda-calculus comparison

Barendregt 1984 (revised ed., Studies in Logic 103) (A: catalogue record).
Chapter and theorem numbers for the lattice of sensible theories and the
strict chain B ⊊ Bη ⊊ H⁺ ⊊ H*: (B)/(C), not confirmed from a table of
contents; the preprint cites the book without section numbers and says so.
Abramsky–Ong, "Full abstraction in the lazy lambda calculus", Inf. Comput.
105(2) (1993) 159–267 (A). Hilbert–Post completeness or a maximal sensible
theory for SF or tree calculus: (C) none found.

## 6. Defunctionalization

Reynolds 1972 (ACM '72, vol. 2, 717–740) and the 1998 HOSC reprint (A);
Danvy–Nielsen PPDP 2001, 162–174 (A).

## 7. Novelty assessment

1. No published categorical, denotational or realizability semantics of tree
   calculus or SF-calculus was found; Jay's own blog leaves the categorical
   model unexplored. The tripos/topos machinery is classical and cited as such.
2. The closest prior treatment of a code modality is Kavvos's comonadic
   exposure on assemblies; the preprint positions the modality relative to it.
3. The effective-topos identification needs applicative morphisms both ways
   (Longley; Johnstone–Robinson inequivalence); the development provides them.
4. Mechanization: first in Lean/Mathlib; first over a partial combinatory
   algebra with exponentials and power objects; **not** the first mechanized
   realizability topos (Chhabra, Cubical Agda, total algebras).

## 8. Still to verify before posting

Barendregt chapter/theorem numbers (printed TOC); exact statements in
Johnstone–Robinson 1989 and Robinson–Rosolini 1990 (full text); abstracts of
Jay 2019 and Longley 1999.

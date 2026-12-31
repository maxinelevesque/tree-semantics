/-
# The search as a first-order program

The data of `GatSearchRun`: the codes of the search's inputs and the
first-order program `gsProg` that `GatSearchRun` proves exact. The program is
`gtProg` of `GatTree` (functions 0 to 30: equality of trees, lookup, append,
substitution, the derivation checker and the presentation checker) followed by
35 new functions (31 to 65), one for each function of `GatSearch`: the
search `gsFind` (function 31) dispatching on the form of the judgement to a
handler, the handlers, the loops over candidates, first-order matching,
tuples of pool terms, root rewrites, and the checked search `gsSearchWith`
(function 65), which runs function 31 and then the checker, function 5, on
its answer. The de Bruijn terms were produced from a version with named
variables by a script outside the repository and tested there, against a
port of `GatSearch`, on the examples and on 400 random judgements;
`GatSearchRun` proves them correct directly, so nothing rests on the script.

* `gsCode`, `gsIn`, `gsAsg`      codes: the search's context (presentation, pool, fuel,
                                  equational budget), its input, and matching assignments
* `gsFindF`, …, `gsSearchF`, `gsNew`   the new functions
* `gsProg`, `gsProg_wf`, `gs_lift`   the program; runs of `gtProg` are runs of `gsProg`

Not proved here: that the program computes anything (`GatSearchRun`).
-/
import TreeCalculus.GatSearch

namespace TreeCalculus
namespace Gat

/-! ## Codes -/

/-- The context of a search: the presentation and the pool, the fuel `n` and
the equational budget `k`. -/
def gsCode (P : Pres) (pool : List Tm) (n k : Nat) : Tree :=
  .fork (.fork (gtPres P) (gtTms pool)) (.fork (Tree.num n) (Tree.num k))

/-- **The input of the search**: its context and the goal. -/
def gsIn (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) : Tree :=
  .fork (gsCode P pool n k) (gtJ J)

/-- A matching assignment as the fork-list of its optional entries. -/
def gsAsg (a : List (Option Tm)) : Tree := Tree.encEnv (a.map (gtOpt gtTm))

theorem gsIn_injective {P P' : Pres} {pool pool' : List Tm} {n n' k k' : Nat} {J J' : Judgement}
    (h : gsIn P pool n k J = gsIn P' pool' n' k' J') :
    P = P' ∧ pool = pool' ∧ n = n' ∧ k = k' ∧ J = J' := by
  simp only [gsIn, gsCode, Tree.fork.injEq, gtPres_eq, gtTms_eq, gt_num_eq, gtJ_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩

/-! ## The program

Functions 31 to 65. Arguments are fork-trees of codes; `c` is the context
`gsCode P pool n k`, and handlers and loops receive `fork c data`. An optional
derivation is `△` (none) or `△ d` (some); a Boolean from function 0 is `△`
(false) or `△△` (true). -/

/-- Function 31: the search `gsFind`. Argument `fork c J` with `c = fork (fork P pool) (fork n k)`; on fuel `n + 1` it dispatches on the form of `J` to the handler, with argument `fork c' payload`, `c'` the context at fuel `n`. -/
def gsFindF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 1)
      .leaf
      .leaf
      (.case
        (.var 1)
        .leaf
        .leaf
        (.case
          (.var 2)
          .leaf
          .leaf
          (.case
            (.var 1)
            .leaf
            (.case
              (.var 7)
              .leaf
              .leaf
              (.case
                (.var 1)
                (.call 32 (.fork (.fork (.var 8) (.fork (.var 2) (.var 3))) (.var 0)))
                (.case
                  (.var 0)
                  (.call 33 (.fork (.fork (.var 9) (.fork (.var 3) (.var 4))) (.var 1)))
                  (.case
                    (.var 0)
                    (.call 34 (.fork (.fork (.var 10) (.fork (.var 4) (.var 5))) (.var 2)))
                    (.case
                      (.var 0)
                      (.call 35 (.fork (.fork (.var 11) (.fork (.var 5) (.var 6))) (.var 3)))
                      (.case
                        (.var 0)
                        (.call 36 (.fork (.fork (.var 12) (.fork (.var 6) (.var 7))) (.var 4)))
                        (.case
                          (.var 0)
                          (.call 37 (.fork (.fork (.var 13) (.fork (.var 7) (.var 8))) (.var 5)))
                          (.case
                            (.var 0)
                            (.call 38
                              (.fork (.fork (.var 14) (.fork (.var 8) (.var 9))) (.var 6)))
                            .leaf
                            .leaf)
                          .leaf)
                        .leaf)
                      .leaf)
                    .leaf)
                  .leaf)
                .leaf))
            .leaf)))))

/-- Function 32: telescopes, `gsTeleStep`. -/
def gsTeleHF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        (.stem (.fork .leaf .leaf))
        .leaf
        (.case
          (.call 31 (.fork (.var 5) (.fork (.stem .leaf) (.fork (.var 3) (.var 1)))))
          .leaf
          (.case
            (.call 31
              (.fork
                (.var 6)
                (.fork .leaf (.fork (.call 2 (.fork (.var 4) (.fork (.var 2) .leaf))) (.var 1)))))
            .leaf
            (.stem (.fork (.stem .leaf) (.fork (.var 1) (.var 0))))
            .leaf)
          .leaf))))

/-- Function 33: sorts, `gsSortStep`. -/
def gsSortHF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 5)
          .leaf
          .leaf
          (.case
            (.var 1)
            .leaf
            .leaf
            (.case
              (.var 2)
              .leaf
              .leaf
              (.case
                (.call 1 (.fork (.var 7) (.var 3)))
                .leaf
                (.case
                  (.var 0)
                  .leaf
                  .leaf
                  (.case
                    (.var 1)
                    (.case
                      (.call 31
                        (.fork
                          (.var 14)
                          (.fork
                            (.stem (.stem (.stem (.stem (.stem .leaf)))))
                            (.fork (.var 12) (.fork (.var 9) (.fork (.var 9) (.var 0)))))))
                      .leaf
                      (.stem (.fork (.stem (.stem .leaf)) (.var 0)))
                      .leaf)
                    .leaf
                    .leaf))
                .leaf)))))))

/-- Function 34: terms, `gsTmStep`. -/
def gsTmHF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 5)
          .leaf
          .leaf
          (.case
            (.var 1)
            .leaf
            .leaf
            (.case
              (.var 2)
              .leaf
              .leaf
              (.case
                (.call 39 (.var 12))
                (.case
                  (.var 0)
                  .leaf
                  (.call 42
                    (.fork
                      (.fork (.var 6) (.fork (.var 2) (.var 0)))
                      (.fork
                        (.var 11)
                        (.call 2
                          (.fork
                            (.call 40 (.fork (.var 4) (.fork (.var 10) (.var 8))))
                            (.call 41 (.var 3)))))))
                  .leaf)
                (.stem (.var 0))
                .leaf)))))))

/-- Function 35: term equations, `gsTmEqStep`. -/
def gsTmEqHF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 7)
            .leaf
            .leaf
            (.case
              (.var 1)
              .leaf
              .leaf
              (.case
                (.var 2)
                .leaf
                .leaf
                (.case
                  (.call 43 (.var 14))
                  (.case
                    (.call 45 (.fork (.var 13) (.fork (.var 12) (.fork .leaf (.var 3)))))
                    (.case
                      (.call 44 (.var 14))
                      (.case
                        (.var 0)
                        .leaf
                        (.case
                          (.call 59
                            (.fork
                              (.fork (.var 6) (.fork (.var 2) (.var 0)))
                              (.fork
                                (.var 13)
                                (.call 2 (.fork (.call 57 (.fork (.var 4) (.var 10))) (.var 3))))))
                          (.case
                            (.case
                              (.call 31
                                (.fork
                                  (.fork (.var 6) (.fork (.var 2) (.var 0)))
                                  (.fork
                                    (.stem (.stem (.stem .leaf)))
                                    (.fork (.var 12) (.fork (.var 8) (.fork (.var 10) (.var 7)))))))
                              .leaf
                              (.stem
                                (.fork
                                  (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))
                                  (.var 0)))
                              .leaf)
                            (.call 60
                              (.fork
                                (.fork (.var 6) (.fork (.var 2) (.var 0)))
                                (.fork
                                  (.var 13)
                                  (.call 2
                                    (.fork
                                      (.call 40 (.fork (.var 4) (.fork (.var 12) (.var 10))))
                                      (.call 41 (.var 3)))))))
                            (.stem (.var 0))
                            .leaf)
                          (.stem (.var 0))
                          .leaf)
                        .leaf)
                      (.stem (.var 0))
                      .leaf)
                    (.stem (.var 0))
                    .leaf)
                  (.stem (.var 0))
                  .leaf))))))))

/-- Function 36: sort equations, `gsSortEqStep`. -/
def gsSortEqHF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 5)
          .leaf
          .leaf
          (.case
            (.var 1)
            .leaf
            .leaf
            (.case
              (.var 2)
              .leaf
              .leaf
              (.case
                (.call 61 (.var 12))
                (.case
                  (.call 62 (.fork (.var 11) (.fork (.var 10) (.fork .leaf (.var 3)))))
                  (.case
                    (.call 63 (.var 12))
                    (.case
                      (.var 0)
                      .leaf
                      (.case
                        (.call 64
                          (.fork
                            (.fork (.var 6) (.fork (.var 2) (.var 0)))
                            (.fork (.var 11) (.call 41 (.var 3)))))
                        (.case
                          (.call 31
                            (.fork
                              (.fork (.var 6) (.fork (.var 2) (.var 0)))
                              (.fork
                                (.stem (.stem (.stem (.stem .leaf))))
                                (.fork (.var 10) (.fork (.var 7) (.var 8))))))
                          .leaf
                          (.stem
                            (.fork
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))
                              (.var 0)))
                          .leaf)
                        (.stem (.var 0))
                        .leaf)
                      .leaf)
                    (.stem (.var 0))
                    .leaf)
                  (.stem (.var 0))
                  .leaf)
                (.stem (.var 0))
                .leaf)))))))

/-- Function 37: argument lists, `gsArgsStep`. -/
def gsArgsHF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 1)
            (.case
              (.var 0)
              (.case
                (.call 31 (.fork (.var 7) (.fork .leaf (.fork .leaf (.var 5)))))
                .leaf
                (.stem
                  (.fork
                    (.stem
                      (.stem
                        (.stem
                          (.stem
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))))))
                    (.var 0)))
                .leaf)
              .leaf
              .leaf)
            .leaf
            (.case
              (.var 2)
              .leaf
              .leaf
              (.case
                (.call 31
                  (.fork
                    (.var 11)
                    (.fork
                      (.stem (.stem .leaf))
                      (.fork (.var 9) (.fork (.var 3) (.call 3 (.fork (.var 7) (.var 1))))))))
                .leaf
                (.case
                  (.call 31
                    (.fork
                      (.var 12)
                      (.fork
                        (.stem (.stem (.stem (.stem (.stem .leaf)))))
                        (.fork (.var 10) (.fork (.var 8) (.fork (.var 3) (.var 1)))))))
                  .leaf
                  (.stem
                    (.fork
                      (.stem
                        (.stem
                          (.stem
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem (.stem (.stem (.stem (.stem .leaf))))))))))))))))))
                      (.fork (.var 1) (.var 0))))
                  .leaf)
                .leaf)))))))

/-- Function 38: lists of equations, `gsArgsEqStep`. -/
def gsArgsEqHF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 0)
            .leaf
            .leaf
            (.case
              (.var 3)
              (.case
                (.var 1)
                (.case
                  (.var 0)
                  (.case
                    (.call 31 (.fork (.var 9) (.fork .leaf (.fork .leaf (.var 7)))))
                    .leaf
                    (.stem
                      (.fork
                        (.stem
                          (.stem
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))))))))
                        (.var 0)))
                    .leaf)
                  .leaf
                  .leaf)
                .leaf
                .leaf)
              .leaf
              (.case
                (.var 3)
                .leaf
                .leaf
                (.case
                  (.var 4)
                  .leaf
                  .leaf
                  (.case
                    (.call 31
                      (.fork
                        (.var 15)
                        (.fork
                          (.stem (.stem (.stem .leaf)))
                          (.fork
                            (.var 13)
                            (.fork (.var 5) (.fork (.var 3) (.call 3 (.fork (.var 11) (.var 1)))))))))
                    .leaf
                    (.case
                      (.call 31
                        (.fork
                          (.var 16)
                          (.fork
                            (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))
                            (.fork
                              (.var 14)
                              (.fork (.var 12) (.fork (.var 5) (.fork (.var 3) (.var 1))))))))
                      .leaf
                      (.stem
                        (.fork
                          (.stem
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem (.stem (.stem (.stem .leaf))))))))))))))))))))
                          (.fork (.var 1) (.var 0))))
                      .leaf)
                    .leaf)))))))))

/-- Function 39: `gsTmSyn`. -/
def gsTmSynF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 5)
          .leaf
          .leaf
          (.case
            (.var 1)
            .leaf
            .leaf
            (.case
              (.var 2)
              .leaf
              .leaf
              (.case
                (.var 7)
                .leaf
                (.case
                  (.call 1 (.fork (.var 0) (.var 10)))
                  .leaf
                  (.case
                    (.call 0 (.fork (.var 0) (.var 8)))
                    .leaf
                    (.case
                      (.call 31 (.fork (.var 14) (.fork .leaf (.fork .leaf (.var 12)))))
                      .leaf
                      (.stem (.fork (.stem (.stem (.stem .leaf))) (.var 0)))
                      .leaf)
                    .leaf)
                  .leaf)
                (.case
                  (.call 1 (.fork (.var 1) (.var 5)))
                  .leaf
                  (.case
                    (.var 0)
                    .leaf
                    .leaf
                    (.case
                      (.var 1)
                      .leaf
                      (.case
                        (.var 0)
                        (.case
                          (.var 1)
                          .leaf
                          .leaf
                          (.case
                            (.call 0 (.fork (.call 3 (.fork (.var 6) (.var 0))) (.var 14)))
                            .leaf
                            (.case
                              (.call 31
                                (.fork
                                  (.var 20)
                                  (.fork
                                    (.stem (.stem (.stem (.stem (.stem .leaf)))))
                                    (.fork (.var 18) (.fork (.var 7) (.fork (.var 7) (.var 2)))))))
                              .leaf
                              (.stem (.fork (.stem (.stem (.stem (.stem .leaf)))) (.var 0)))
                              .leaf)
                            .leaf))
                        .leaf
                        .leaf)
                      .leaf))
                  .leaf))))))))

/-- Function 40: `gsSyn`, argument `fork P (fork Γ t)`. -/
def gsSynF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        (.case (.call 1 (.fork (.var 0) (.var 2))) .leaf (.fork (.var 0) .leaf) .leaf)
        (.case
          (.call 1 (.fork (.var 1) (.var 5)))
          .leaf
          (.case
            (.var 0)
            .leaf
            .leaf
            (.case
              (.var 1)
              .leaf
              (.case
                (.var 0)
                (.case (.var 1) .leaf .leaf (.fork (.call 3 (.fork (.var 6) (.var 0))) .leaf))
                .leaf
                .leaf)
              .leaf))
          .leaf))))

/-- Function 41: `gsSorts`, argument the pool. -/
def gsSortsF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case (.var 1) .leaf (.call 41 (.var 1)) (.fork (.var 3) (.call 41 (.var 2)))))

/-- Function 42: `gsConvLoop`, argument `fork c (fork (fork Γ (fork t A)) As)`. -/
def gsConvLoopF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 1)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 4)
            .leaf
            .leaf
            (.case
              (.call 0 (.fork (.var 1) (.var 2)))
              (.case
                (.case
                  (.call 31
                    (.fork
                      (.var 9)
                      (.fork (.stem (.stem .leaf)) (.fork (.var 5) (.fork (.var 3) (.var 1))))))
                  .leaf
                  (.case
                    (.call 31
                      (.fork
                        (.var 10)
                        (.fork
                          (.stem (.stem (.stem (.stem .leaf))))
                          (.fork (.var 6) (.fork (.var 2) (.var 3))))))
                    .leaf
                    (.stem
                      (.fork
                        (.stem (.stem (.stem (.stem (.stem .leaf)))))
                        (.fork (.var 3) (.fork (.var 1) (.var 0)))))
                    .leaf)
                  .leaf)
                (.call 42 (.fork (.var 9) (.fork (.var 7) (.var 0))))
                (.stem (.var 0))
                .leaf)
              (.call 42 (.fork (.var 10) (.fork (.var 8) (.var 1))))
              .leaf))))))

/-- Function 43: `gsRefl`. -/
def gsReflF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.call 0 (.fork (.var 3) (.var 1)))
            .leaf
            (.case
              (.call 31
                (.fork
                  (.var 8)
                  (.fork (.stem (.stem .leaf)) (.fork (.var 6) (.fork (.var 4) (.var 1))))))
              .leaf
              (.stem (.fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.var 0)))
              .leaf)
            .leaf)))))

/-- Function 44: `gsOpCong`. -/
def gsOpCongF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 7)
            .leaf
            .leaf
            (.case
              (.var 1)
              .leaf
              .leaf
              (.case
                (.var 2)
                .leaf
                .leaf
                (.case
                  (.var 9)
                  .leaf
                  .leaf
                  (.case
                    (.var 9)
                    .leaf
                    .leaf
                    (.case
                      (.call 0 (.fork (.var 3) (.var 1)))
                      .leaf
                      (.case
                        (.call 1 (.fork (.var 4) (.var 8)))
                        .leaf
                        (.case
                          (.var 0)
                          .leaf
                          .leaf
                          (.case
                            (.var 1)
                            .leaf
                            (.case
                              (.var 0)
                              (.case
                                (.var 1)
                                .leaf
                                .leaf
                                (.case
                                  (.call 0 (.fork (.call 3 (.fork (.var 9) (.var 0))) (.var 17)))
                                  .leaf
                                  (.case
                                    (.call 31
                                      (.fork
                                        (.var 25)
                                        (.fork
                                          (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))
                                          (.fork
                                            (.var 23)
                                            (.fork
                                              (.var 10)
                                              (.fork (.var 10) (.fork (.var 8) (.var 2))))))))
                                    .leaf
                                    (.stem
                                      (.fork
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem (.stem (.stem (.stem (.stem .leaf))))))))))
                                        (.var 0)))
                                    .leaf)
                                  .leaf))
                              .leaf
                              .leaf)
                            .leaf))
                        .leaf)
                      .leaf))))))))))

/-- Function 45: `gsAxLoop`, argument `fork c (fork g (fork (num j) Ps))`. -/
def gsAxLoopF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 3)
          .leaf
          .leaf
          (.case
            (.var 0)
            .leaf
            .leaf
            (.case
              (.var 0)
              .leaf
              .leaf
              (.case
                (.var 11)
                .leaf
                .leaf
                (.case
                  (.var 1)
                  .leaf
                  .leaf
                  (.case
                    (.var 2)
                    .leaf
                    .leaf
                    (.case
                      (.var 12)
                      .leaf
                      .leaf
                      (.case
                        (.var 1)
                        .leaf
                        .leaf
                        (.case
                          (.var 1)
                          (.call 45
                            (.fork (.var 21) (.fork (.var 19) (.fork (.stem (.var 17)) (.var 2)))))
                          (.case
                            (.var 0)
                            (.call 45
                              (.fork
                                (.var 22)
                                (.fork (.var 20) (.fork (.stem (.var 18)) (.var 3)))))
                            (.case
                              (.var 0)
                              (.case
                                (.var 2)
                                .leaf
                                .leaf
                                (.case
                                  (.var 0)
                                  .leaf
                                  .leaf
                                  (.case
                                    (.var 0)
                                    .leaf
                                    .leaf
                                    (.case
                                      (.call 46
                                        (.fork
                                          (.var 29)
                                          (.fork
                                            (.fork
                                              (.var 23)
                                              (.fork
                                                (.var 5)
                                                (.fork
                                                  (.fork
                                                    (.var 3)
                                                    (.fork (.var 1) (.fork (.var 0) .leaf)))
                                                  (.fork
                                                    (.var 21)
                                                    (.fork (.var 19) (.fork (.var 18) .leaf))))))
                                            (.fork
                                              (.fork
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem (.stem (.stem .leaf)))))))))))
                                                (.var 25))
                                              (.call 47
                                                (.fork
                                                  (.var 14)
                                                  (.fork
                                                    (.var 5)
                                                    (.fork
                                                      (.fork
                                                        (.var 3)
                                                        (.fork (.var 1) (.fork (.var 0) .leaf)))
                                                      (.fork
                                                        (.var 21)
                                                        (.fork (.var 19) (.fork (.var 18) .leaf)))))))))))
                                      (.call 45
                                        (.fork
                                          (.var 29)
                                          (.fork (.var 27) (.fork (.stem (.var 25)) (.var 10)))))
                                      (.stem (.var 0))
                                      .leaf))))
                              (.case
                                (.var 0)
                                (.call 45
                                  (.fork
                                    (.var 24)
                                    (.fork (.var 22) (.fork (.stem (.var 20)) (.var 5)))))
                                .leaf
                                .leaf)
                              .leaf)
                            .leaf)
                          .leaf))))))))))))

/-- Function 46: `gsSigLoop`, argument `fork c (fork (fork Γ (fork Δ (fork pats tgts))) (fork (fork tag (num j)) σs))`. -/
def gsSigLoopF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 3)
          .leaf
          .leaf
          (.case
            (.var 0)
            .leaf
            .leaf
            (.case
              (.var 0)
              .leaf
              .leaf
              (.case
                (.var 7)
                .leaf
                .leaf
                (.case
                  (.var 8)
                  .leaf
                  .leaf
                  (.case
                    (.call 0 (.fork (.call 4 (.fork (.var 1) (.var 5))) (.var 4)))
                    (.call 46 (.fork (.var 15) (.fork (.var 13) (.fork (.var 11) (.var 0)))))
                    (.case
                      (.case
                        (.call 31
                          (.fork
                            (.var 16)
                            (.fork
                              (.stem (.stem (.stem (.stem (.stem .leaf)))))
                              (.fork (.var 10) (.fork (.var 2) (.fork (.var 2) (.var 8)))))))
                        .leaf
                        (.stem (.fork (.var 5) (.fork (.var 4) (.fork (.var 3) (.var 0)))))
                        .leaf)
                      (.call 46 (.fork (.var 16) (.fork (.var 14) (.fork (.var 12) (.var 1)))))
                      (.stem (.var 0))
                      .leaf)
                    .leaf)))))))))

/-- Function 47: `gsCands`, argument `fork pool (fork Δ (fork pats tgts))`. -/
def gsCandsF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.call 2
        (.fork
          (.case (.call 48 (.fork (.var 1) (.var 0))) .leaf (.fork (.var 0) .leaf) .leaf)
          (.call 54 (.fork (.var 3) (.var 1)))))))

/-- Function 48: `gsMatchAll`, argument `fork Δ (fork pats tgts)`. -/
def gsMatchAllF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.call 50 (.fork (.var 1) (.fork (.var 0) (.call 52 (.var 3)))))
        .leaf
        (.call 53 (.var 0))
        .leaf)))

/-- Function 49: `gsMatch`, argument `fork p (fork t a)`. -/
def gsMatchF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 3)
        .leaf
        (.case
          (.call 1 (.fork (.var 0) (.var 1)))
          .leaf
          (.case
            (.var 0)
            (.stem (.call 51 (.fork (.var 1) (.fork (.var 3) (.var 2)))))
            (.case (.call 0 (.fork (.var 0) (.var 4))) .leaf (.stem (.var 4)) .leaf)
            .leaf)
          .leaf)
        (.case
          (.var 3)
          .leaf
          .leaf
          (.case
            (.call 0 (.fork (.var 3) (.var 1)))
            .leaf
            (.call 50 (.fork (.var 3) (.fork (.var 1) (.var 5))))
            .leaf)))))

/-- Function 50: `gsMatchL`, argument `fork ps (fork ts a)`. -/
def gsMatchLF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 3)
        (.case (.var 1) (.stem (.var 0)) .leaf .leaf)
        .leaf
        (.case
          (.var 3)
          .leaf
          .leaf
          (.case
            (.call 49 (.fork (.var 3) (.fork (.var 1) (.var 4))))
            .leaf
            (.call 50 (.fork (.var 3) (.fork (.var 1) (.var 0))))
            .leaf)))))

/-- Function 51: `List.set i (some t)` on an assignment, argument `fork (num i) (fork t a)`. -/
def gsSetF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 5)
          (.fork (.stem (.var 3)) (.var 0))
          (.fork (.var 2) (.call 51 (.fork (.var 0) (.fork (.var 4) (.var 1)))))
          .leaf))))

/-- Function 52: `gsNones`. -/
def gsNonesF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.fork .leaf (.call 52 (.var 0))))

/-- Function 53: `gsAllSome`. -/
def gsAllSomeF : Tree.FO :=
  (.case
    (.var 0)
    (.stem .leaf)
    .leaf
    (.case
      (.var 1)
      .leaf
      (.case (.call 53 (.var 1)) .leaf (.stem (.fork (.var 1) (.var 0))) .leaf)
      .leaf))

/-- Function 54: `gsTuples`, argument `fork pool Δ`. -/
def gsTuplesF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      (.fork .leaf .leaf)
      .leaf
      (.call 55 (.fork (.var 3) (.call 54 (.fork (.var 3) (.var 0)))))))

/-- Function 55: `gsProd`, argument `fork ps T`. -/
def gsProdF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 1)
      .leaf
      .leaf
      (.call 2 (.fork (.call 56 (.fork (.var 1) (.var 2))) (.call 55 (.fork (.var 0) (.var 2)))))))

/-- Function 56: `gsConsAll`, argument `fork p T`. -/
def gsConsAllF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.fork (.fork (.var 3) (.var 1)) (.call 56 (.fork (.var 3) (.var 0))))))

/-- Function 57: `gsRw`, argument `fork Ps t`. -/
def gsRwF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 1)
      .leaf
      .leaf
      (.case
        (.var 1)
        .leaf
        .leaf
        (.case
          (.var 1)
          (.call 57 (.fork (.var 2) (.var 4)))
          (.case
            (.var 0)
            (.call 57 (.fork (.var 3) (.var 5)))
            (.case
              (.var 0)
              (.case
                (.var 2)
                .leaf
                .leaf
                (.case
                  (.var 0)
                  .leaf
                  .leaf
                  (.case
                    (.var 0)
                    .leaf
                    .leaf
                    (.call 2
                      (.fork
                        (.call 58 (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.var 12)))))
                        (.call 2
                          (.fork
                            (.call 58
                              (.fork (.var 5) (.fork (.var 1) (.fork (.var 3) (.var 12)))))
                            (.call 57 (.fork (.var 10) (.var 12))))))))))
              (.case (.var 0) (.call 57 (.fork (.var 5) (.var 7))) .leaf .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 58: `gsRw1`, argument `fork Δ (fork l (fork r t))`. -/
def gsRw1F : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.call 48 (.fork (.var 5) (.fork (.fork (.var 3) .leaf) (.fork (.var 0) .leaf))))
          .leaf
          (.fork (.call 3 (.fork (.var 0) (.var 2))) .leaf)
          .leaf))))

/-- Function 59: `gsTransLoop`. -/
def gsTransLoopF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 1)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 0)
            .leaf
            .leaf
            (.case
              (.var 6)
              .leaf
              .leaf
              (.case
                (.call 0 (.fork (.var 1) (.var 5)))
                (.case
                  (.call 0 (.fork (.var 1) (.var 3)))
                  (.case
                    (.case
                      (.call 31
                        (.fork
                          (.var 11)
                          (.fork
                            (.stem (.stem (.stem .leaf)))
                            (.fork (.var 7) (.fork (.var 5) (.fork (.var 1) (.var 2)))))))
                      .leaf
                      (.case
                        (.call 31
                          (.fork
                            (.var 12)
                            (.fork
                              (.stem (.stem (.stem .leaf)))
                              (.fork (.var 8) (.fork (.var 2) (.fork (.var 4) (.var 3)))))))
                        .leaf
                        (.stem
                          (.fork
                            (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))
                            (.fork (.var 3) (.fork (.var 1) (.var 0)))))
                        .leaf)
                      .leaf)
                    (.call 59 (.fork (.var 11) (.fork (.var 9) (.var 0))))
                    (.stem (.var 0))
                    .leaf)
                  (.call 59 (.fork (.var 12) (.fork (.var 10) (.var 1))))
                  .leaf)
                (.call 59 (.fork (.var 12) (.fork (.var 10) (.var 1))))
                .leaf)))))))

/-- Function 60: `gsConvEqLoop`. -/
def gsConvEqLoopF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 1)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 0)
            .leaf
            .leaf
            (.case
              (.var 6)
              .leaf
              .leaf
              (.case
                (.call 0 (.fork (.var 1) (.var 2)))
                (.case
                  (.case
                    (.call 31
                      (.fork
                        (.var 11)
                        (.fork
                          (.stem (.stem (.stem .leaf)))
                          (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 1)))))))
                    .leaf
                    (.case
                      (.call 31
                        (.fork
                          (.var 12)
                          (.fork
                            (.stem (.stem (.stem (.stem .leaf))))
                            (.fork (.var 8) (.fork (.var 2) (.var 3))))))
                      .leaf
                      (.stem
                        (.fork
                          (.stem
                            (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))))
                          (.fork (.var 3) (.fork (.var 1) (.var 0)))))
                      .leaf)
                    .leaf)
                  (.call 60 (.fork (.var 11) (.fork (.var 9) (.var 0))))
                  (.stem (.var 0))
                  .leaf)
                (.call 60 (.fork (.var 12) (.fork (.var 10) (.var 1))))
                .leaf)))))))

/-- Function 61: `gsSortRefl`. -/
def gsSortReflF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.call 0 (.fork (.var 1) (.var 0)))
          .leaf
          (.case
            (.call 31 (.fork (.var 6) (.fork (.stem .leaf) (.fork (.var 4) (.var 2)))))
            .leaf
            (.stem
              (.fork
                (.stem
                  (.stem
                    (.stem
                      (.stem
                        (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))))))
                (.var 0)))
            .leaf)
          .leaf))))

/-- Function 62: `gsSortAxLoop`. -/
def gsSortAxLoopF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 3)
          .leaf
          .leaf
          (.case
            (.var 0)
            .leaf
            .leaf
            (.case
              (.var 9)
              .leaf
              .leaf
              (.case
                (.var 1)
                .leaf
                .leaf
                (.case
                  (.var 2)
                  .leaf
                  .leaf
                  (.case
                    (.var 10)
                    .leaf
                    .leaf
                    (.case
                      (.var 1)
                      .leaf
                      .leaf
                      (.case
                        (.var 1)
                        (.call 62
                          (.fork (.var 19) (.fork (.var 17) (.fork (.stem (.var 15)) (.var 2)))))
                        (.case
                          (.var 0)
                          (.call 62
                            (.fork (.var 20) (.fork (.var 18) (.fork (.stem (.var 16)) (.var 3)))))
                          (.case
                            (.var 0)
                            (.call 62
                              (.fork
                                (.var 21)
                                (.fork (.var 19) (.fork (.stem (.var 17)) (.var 4)))))
                            (.case
                              (.var 0)
                              (.case
                                (.var 3)
                                .leaf
                                .leaf
                                (.case
                                  (.var 0)
                                  .leaf
                                  .leaf
                                  (.case
                                    (.call 46
                                      (.fork
                                        (.var 26)
                                        (.fork
                                          (.fork
                                            (.var 20)
                                            (.fork
                                              (.var 3)
                                              (.fork
                                                (.fork (.var 1) (.fork (.var 0) .leaf))
                                                (.fork (.var 18) (.fork (.var 17) .leaf)))))
                                          (.fork
                                            (.fork
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem
                                                      (.stem
                                                        (.stem
                                                          (.stem
                                                            (.stem
                                                              (.stem
                                                                (.stem
                                                                  (.stem
                                                                    (.stem
                                                                      (.stem
                                                                        (.stem
                                                                          (.stem (.stem .leaf))))))))))))))))
                                              (.var 22))
                                            (.call 47
                                              (.fork
                                                (.var 13)
                                                (.fork
                                                  (.var 3)
                                                  (.fork
                                                    (.fork (.var 1) (.fork (.var 0) .leaf))
                                                    (.fork (.var 18) (.fork (.var 17) .leaf))))))))))
                                    (.call 62
                                      (.fork
                                        (.var 26)
                                        (.fork (.var 24) (.fork (.stem (.var 22)) (.var 9)))))
                                    (.stem (.var 0))
                                    .leaf)))
                              .leaf
                              .leaf)
                            .leaf)
                          .leaf)
                        .leaf)))))))))))

/-- Function 63: `gsSortCong`. -/
def gsSortCongF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 0)
        .leaf
        .leaf
        (.case
          (.var 5)
          .leaf
          .leaf
          (.case
            (.var 1)
            .leaf
            .leaf
            (.case
              (.var 2)
              .leaf
              .leaf
              (.case
                (.var 7)
                .leaf
                .leaf
                (.case
                  (.var 8)
                  .leaf
                  .leaf
                  (.case
                    (.call 0 (.fork (.var 3) (.var 1)))
                    .leaf
                    (.case
                      (.call 1 (.fork (.var 4) (.var 8)))
                      .leaf
                      (.case
                        (.var 0)
                        .leaf
                        .leaf
                        (.case
                          (.var 1)
                          (.case
                            (.call 31
                              (.fork
                                (.var 19)
                                (.fork
                                  (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))
                                  (.fork
                                    (.var 17)
                                    (.fork (.var 6) (.fork (.var 6) (.fork (.var 4) (.var 0))))))))
                            .leaf
                            (.stem
                              (.fork
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem
                                            (.stem
                                              (.stem
                                                (.stem
                                                  (.stem
                                                    (.stem (.stem (.stem (.stem (.stem .leaf)))))))))))))))
                                (.var 0)))
                            .leaf)
                          .leaf
                          .leaf))
                      .leaf)
                    .leaf)))))))))

/-- Function 64: `gsSortTransLoop`. -/
def gsSortTransLoopF : Tree.FO :=
  (.case
    (.var 0)
    .leaf
    .leaf
    (.case
      (.var 0)
      .leaf
      .leaf
      (.case
        (.var 1)
        .leaf
        .leaf
        (.case
          (.var 0)
          .leaf
          .leaf
          (.case
            (.var 4)
            .leaf
            .leaf
            (.case
              (.call 0 (.fork (.var 1) (.var 3)))
              (.case
                (.call 0 (.fork (.var 1) (.var 2)))
                (.case
                  (.case
                    (.call 31
                      (.fork
                        (.var 9)
                        (.fork
                          (.stem (.stem (.stem (.stem .leaf))))
                          (.fork (.var 5) (.fork (.var 3) (.var 1))))))
                    .leaf
                    (.case
                      (.call 31
                        (.fork
                          (.var 10)
                          (.fork
                            (.stem (.stem (.stem (.stem .leaf))))
                            (.fork (.var 6) (.fork (.var 2) (.var 3))))))
                      .leaf
                      (.stem
                        (.fork
                          (.stem
                            (.stem
                              (.stem
                                (.stem
                                  (.stem
                                    (.stem
                                      (.stem
                                        (.stem
                                          (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))))))))
                          (.fork (.var 3) (.fork (.var 1) (.var 0)))))
                      .leaf)
                    .leaf)
                  (.call 64 (.fork (.var 9) (.fork (.var 7) (.var 0))))
                  (.stem (.var 0))
                  .leaf)
                (.call 64 (.fork (.var 10) (.fork (.var 8) (.var 1))))
                .leaf)
              (.call 64 (.fork (.var 10) (.fork (.var 8) (.var 1))))
              .leaf))))))

/-- Function 65: **the checked search** `gsSearchWith`: run `gsFindF`, then the checker (function 5) on its answer. -/
def gsSearchF : Tree.FO :=
  (.case
    (.call 31 (.var 0))
    .leaf
    (.case
      (.var 1)
      .leaf
      .leaf
      (.case
        (.var 1)
        .leaf
        .leaf
        (.case
          (.var 1)
          .leaf
          .leaf
          (.case
            (.var 2)
            .leaf
            .leaf
            (.case
              (.call 5 (.fork (.var 3) (.fork (.var 6) (.var 8))))
              .leaf
              (.stem (.var 9))
              .leaf)))))
    .leaf)

/-- The new functions, 31 to 65. -/
def gsNew : List Tree.FO :=
  [gsFindF,
   gsTeleHF,
   gsSortHF,
   gsTmHF,
   gsTmEqHF,
   gsSortEqHF,
   gsArgsHF,
   gsArgsEqHF,
   gsTmSynF,
   gsSynF,
   gsSortsF,
   gsConvLoopF,
   gsReflF,
   gsOpCongF,
   gsAxLoopF,
   gsSigLoopF,
   gsCandsF,
   gsMatchAllF,
   gsMatchF,
   gsMatchLF,
   gsSetF,
   gsNonesF,
   gsAllSomeF,
   gsTuplesF,
   gsProdF,
   gsConsAllF,
   gsRwF,
   gsRw1F,
   gsTransLoopF,
   gsConvEqLoopF,
   gsSortReflF,
   gsSortAxLoopF,
   gsSortCongF,
   gsSortTransLoopF,
   gsSearchF]

/-- **The search program**: `gtProg` followed by the 35 new functions. -/
def gsProg : List Tree.FO := gtProg ++ gsNew

theorem gsProg_length : gsProg.length = 66 := by decide

theorem gsProg_wf : Tree.WFP gsProg := by
  intro f body h
  have hall : gsProg.all (fun b => gtWfeB gsProg.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

theorem gs_prog_lookup {f : Nat} {b : Tree.FO} (h : gtProg[f]? = some b) : gsProg[f]? = some b := by
  have hlt : f < gtProg.length := by
    apply Nat.lt_of_not_le
    intro hc
    rw [List.getElem?_eq_none hc] at h
    cases h
  unfold gsProg
  rw [List.getElem?_append_left hlt]
  exact h

/-- Runs of the checker's program are runs of the search program. -/
theorem gs_lift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run gtProg env e r) :
    Tree.Run gsProg env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hP _ ih ihb => exact .call ih (gs_prog_lookup hP) ihb

end Gat
end TreeCalculus

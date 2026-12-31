/-
# Searching with the symbolic machine, and the function `f` again

The confirmer's search (`search_r`) runs a check on a symbolic input, splits a
needed symbol by its table (a function symbol by the K split, `Code.alts`), and
combines the branches' verdicts. Over the
symbolic machine (`SymMachine`), a split no longer re-runs the whole check: the
branch resumes the paused state with the alternative substituted in every
register and frame, as STREAM_TYPES_PLAN, Part 3 proposes. Here the search is
proved sound in both directions. For a stable check (`Stable`: what it accepts
stays accepted under instantiation), `Proved` holds of every typed instance,
because each typed instance of a needing state is an instance of exactly one
branch, and each branch's run stands for all of its instances. `Refuted`
comes only from a ground input, re-run concretely on disp's evaluator. The
walker's bug is then closed by construction. On disp's
`f := λh. △ h (△ △ (△ △ △)) (△ △ △)` with `h` a `Nat` symbol, the machine
never reads an encoding of `h`. It needs `h` at the K-discard test on
`△ h 2`. `zero` answers `2` and every successor answers `zero`, so
`∀ n, f n = zero` is refuted with the witness `zero`, and `f : Nat → Nat` is
proved.

The checks have the confirmer's arrow rule: a call answer `h x`, with `h` of
arrow code `d → c`, is accepted at `c` when `x` is accepted at `d` (`memV`).
The head's arrow code (`nCode`) is a function symbol's code, or, for a curried
hypothesis, the code of an accepted call answer whose codomain is itself an
arrow, so `(h x) y` with `h : D → (D' → C)` is accepted at `C` when `x` is
accepted at `D` and `y` at `D'`. It is stable because an arrow code's members are the partially
correct functions (`Code.Mem`) and the answer used is disp's: stability asks
that the accepted value's neutrals be answered (`AnsweredV`), and the search
keeps every neutral answered, since neutrals are calls the run made, answered
whenever the instance finishes (`smRun_cover`). With the identity rule and the
K-discard call of `SymMachine`, disp's compiled `{f} => f t` on an
`f : Nat → Nat` symbol runs to the call answer `f t` in two dispatches, and
"`{f} => f t` maps every `f : Nat → Nat` to a Nat" is proved. The verdict and
the hypothesis are read the same way, as partial correctness, so a proved
claim is a membership in the arrow code (`checkClaim_mem`). With the K split,
disp's `{f} => f (f t)` is proved too, after one split, with one count per
branch; and a curried hypothesis applied twice, `{f} => f t t`, is called
twice and its answer judged by the arrow rule through the codomain.

* `Verdict`, `combine`, `smSearch`, `checkClaim`   the search, by depth of splits and fuel per
                                    run, and the claim "`f` maps every member of `c` to an
                                    accepted value"
* `Code.base`, `memV`, `natV`, `boolV`, `nCode`   membership checks, with **the arrow rule** at
                                    every code, its head's arrow code given by `nCode` (a function
                                    symbol, `nk f`, or an accepted call answer of arrow code); at a
                                    quotient, its base's (`Code.mem_base`)
* `memVB_nCode_sound`, `Code.mem_arr_kfree`   **the arrow rule is sound under partial arrow
                                    membership, curried hypotheses included**: an accepted value
                                    is a member, and a value with an arrow code a member of it
* `Stable`, `memV_stable`, `natV_stable`, `boolV_stable`, `eqV_stable`   checks whose acceptance
                                    survives instantiation by typed fillings and disp's answers:
                                    is a member of a code (arrow rule included), is a natural,
                                    is a boolean, is a given tree
* `smSearch_proved`, `checkClaim_proved`   **`Proved` is sound**: wherever disp's evaluator
                                    finishes on a member, the result is in the check's property
                                    (the K split included, by `split_cover_alts`)
* `checkClaim_mem`                  **a proved claim at a code `c'` is a membership in `c → c'`**
* `smSearch_total`, `checkClaim_total`   **`Proved` with no calls is total**: disp's evaluator
                                    finishes on every member, in the property
* `smSearch_refuted`, `checkClaim_refuted`   **`Refuted` is a ground rejection**: a member on
                                    which disp's evaluator answers a tree the check rejects; a
                                    counterexample to the property when the check is complete
                                    for it, as the data checks are on known trees (not at arrow
                                    codomains, where `memV` rejects every known function)
* `twoT_symbolic`, `twoT_succ_uniform`   `f` (as compiled here by `Expr.lam`) needs `h` at the
                                    K-discard; `zero` answers
                                    `2` at count `4`, and every successor answers `zero` at
                                    count `7`, one count for all
* `head_needs`                      `△ h 2` applied needs `h` at the head
* `twoT_checks`, `twoT_nat`, `twoT_not_zero`   **`∀ n, f n = zero` is refuted on `zero`, and
                                    `f : Nat → Nat` is proved**
* `split_examples`                  `bad` is refuted on `zero`; `λh. △ h △ △` is proved `zero` on
                                    naturals and refuted on trees, at `△ △`
* `twiceFork_symbolic`, `twiceFork_cost_sym`   a function hypothesis called twice through
                                    `callT`: `12 + 2 · kc g m` for every `g`, as `twiceFork_cost`
* `dispF`, `dispBad`, `dispZeroT`, `disp_compiled_examples`   the same programs as disp's own
                                    compiler builds them (it eta-reduces, `[h](t h) = t`): the
                                    same verdicts, at disp's lower counts; `f` needs `h` at the
                                    K-discard after two dispatches
* `dispI_symbolic`                  **disp's identity passes a `Nat` symbol through with no
                                    split**, and a function symbol too
* `dispApply_symbolic`, `dispApply_cost`   **disp's `{f} => f t` on a `Nat → Nat` symbol is not
                                    stuck**: the call answer `f t` after two dispatches and one
                                    call, `2 + kc g m` for every `g`; the claim is proved
* `dispApply_runs`                  concretely, `3` steps on the identity, `2` on `△ △ 2`
* `dispApply_nat`, `dispApply_mem`   **`{f} => f t` maps every `f : Nat → Nat` to a Nat**
                                    (partial correctness)
* `memV_examples`                   the arrow rule judges the argument at the domain and asks
                                    for the check's code as codomain
* `higher_order_open`, `dispApplyStem_false`   **false higher-order claims are not proved**:
                                    a wrong codomain, a wrong answer, and an argument outside the
                                    domain (`{f} => f (t t)`, false on the identity) end `Open`
* `dispTwice_symbolic`, `dispTwice_branches`   **disp's `{f} => f (f t)` is split, not stuck**:
                                    after two dispatches the K-discard test needs `f`; on
                                    `△ △ w` it answers `w`, on `nk f'` it makes the two calls; the
                                    claim at `Nat → Nat` is proved after one split
* `dispTwice_cost_k`, `dispTwice_cost_nk`, `dispTwice_runs`   **one count per branch**: `2` on
                                    every `△ △ w`, `4 + m₁ + m₂` on every other `g`
* `dispTwice_nat`, `dispTwice_mem`   **`{f} => f (f t)` maps every `f : Nat → Nat` to a Nat**
                                    (partial correctness)
* `dispTwice_open`                  "it answers zero" and "it answers a Nat on every
                                    `f : Nat → Bool`" stay `Open`; the first is false on `△ △ 1`
* `dispCurry_symbolic`, `dispCurry_cost`, `dispCurry_nat`   **a curried hypothesis applied
                                    twice**: `{f} => f t t` on `f : Nat → Nat → Nat` calls `f` and
                                    then `f t`, `3 + kc g m₁ + kc (g t) m₂` for every `g`, and is
                                    proved to answer a Nat
* `memV_curried`                    the arrow rule through the codomain: `f t` at `Nat → Nat`,
                                    `(f t) x` at `Nat` when `x` is a Nat
* `curried_open`, `dispCurryStem_false`   false curried claims stay `Open`: `{f} => f t (t t)`
                                    (false on `K I`), and wrong codomains

Not proved here. With calls, `Proved` is partial correctness only, since a
call may diverge; termination is proved only for proofs that made no call.
A rejection on a symbolic input is `Open`; the confirmer instead splits the
first splittable input symbol after a symbolic `"No"`. The arrow rule accepts
a call answer when its head has an arrow code (`nCode`): a function symbol, a
function known not to be `△ △ w`, or an accepted call answer whose codomain's
base is an arrow (the confirmer's accepts only a function symbol's answer);
a call answer whose argument is outside the domain is rejected, where the
confirmer reports it stuck, and a function symbol of a quotient over an arrow
code is not a head. A curried answer met at the K-discard test with a second
branch not written `△ △ u` is stuck (a neutral is never split, `SymMachine`).
The `Tree` check accepts every value (every tree
is a member); the confirmer's grade rule there (a coarse symbol at a fine
position) is not modelled. `twiceFork` at `Nat` stays `Open`: its answer `△ (g △) (g △)` is
not a natural for every `g`. The search is not complete: it is bounded by
depth and fuel, and nothing says a function that reads its input only through
constructors is proved. The store of related pairs (grounding) and streams
are not modelled; induction is in `SymInduction`, with a search that re-runs
from the start, and quotients' relations and normalizers in `SymQuotient`. The examples are checked by `decide`
at small fuel. `twoT`, `badT`, `zeroT` and `twiceFork` are compiled by this
repository's bracket abstraction (`Expr.lam`), not by disp's compiler, which
eta-reduces; the counts stated for them are counts of these trees, and
`disp_compiled_examples` gives disp's own trees (read from disp's compiler at
`origin/main`, 14 Oct 2026; `dispI`, `dispApply` and `dispApplyStem` at
`a1e0f07`, 16 Oct 2026). `dispTwice` is `S I (S I (K t))`, as disp compiles
`{f} => f (f t)`; `dispCurry` and `dispCurryStem` are written here by disp's
rule for applications (`S` of the two abstractions, `{f} => f t` being
`S I (K t)`), not read from disp's printer. The depth `d` of `smSearch` counts search levels
including the final run and check, so a claim that needs `s` splits needs
`d ≥ s + 1`; disp's `search_r` checks before testing its split depth.
-/
import TreeCalculus.SymMachine

namespace TreeCalculus
namespace Tree
namespace SymM

/-! ## The search -/

/-- A verdict: `Proved` (flagged when no branch made a call), `Refuted t` with
a ground witness the check rejects, or `Open` with the reason. -/
inductive Verdict where
  | proved (callFree : Bool)
  | refuted (t : Tree)
  | open_ (w : Why)
  deriving DecidableEq, Repr

/-- `combine`: a refuted branch refutes; all branches proved proves; else open. -/
def combine : List Verdict → Verdict
  | [] => .proved true
  | v :: vs =>
    match v, combine vs with
    | .refuted t, _ => .refuted t
    | _, .refuted t => .refuted t
    | .proved b, .proved b' => .proved (b && b')
    | .open_ w, _ => .open_ w
    | _, .open_ w => .open_ w

/-- A proof is call-free only if the run before the split was. -/
def andFree (a : Bool) : Verdict → Verdict
  | .proved b => .proved (a && b)
  | v => v

/-- Membership, as a test, for the ground counterexample (none at an arrow; a
quotient's base at a quotient). -/
def Code.memB : Code → Tree → Bool
  | .nat, t => isNatB t
  | .bool, t => t == .leaf || t == .stem .leaf
  | .tree, _ => true
  | .arr _ _, _ => false
  | .quot b _, t => b.memB t

theorem Code.memB_sound {c : Code} {t : Tree} (h : c.memB t = true) : c.Mem t := by
  induction c with
  | nat => exact isNatB_iff.1 h
  | bool =>
    simp only [Code.memB, Bool.or_eq_true, beq_iff_eq] at h
    exact h
  | tree => trivial
  | arr _ _ => simp [Code.memB] at h
  | quot b _ ih => exact ih h

/-- What the search does with a finished branch: the check accepts the
symbolic result, or, on a ground input, the claim's function is re-run
concretely and a rejected member of the domain refutes. -/
def onDone (chk : Val → Bool) (fuel : Nat) (f : Tree) (c : Code) (v : Val) (calls : List SCall)
    (inp : Val) : Verdict :=
  if chk v then .proved calls.isEmpty
  else
    match inp with
    | .known t =>
      match runDisp fuel f t with
      | some (r, _) => if !chk (.known r) && c.memB t then .refuted t else .open_ (.rejected v)
      | none => .open_ .fuel
    | _ => .open_ (.rejected v)

/-- **The search** (`search_r` over the machine): run; at `Done` judge; at
`Need s` split `s` by its table, or a function symbol by the K split
(`Code.alts`), with names fresh for the state, substitute
each alternative in every register and frame (and in the tracked input), and
resume each branch; combine. Fuel bounds each run; `d` counts search levels,
the final run and check included, so `s` splits need `d ≥ s + 1`. -/
def smSearch (chk : Val → Bool) (fuel : Nat) (f : Tree) (c : Code) :
    Nat → SMachine → Val → Verdict
  | 0, _, _ => .open_ .depth
  | d + 1, m, inp =>
    match smRun fuel m with
    | ⟨.live (.done v), _, calls⟩ => onDone chk fuel f c v calls inp
    | ⟨.need s m', _, calls⟩ =>
      match s.1.alts (freshK m') with
      | some alts => andFree calls.isEmpty
          (combine (alts.map fun alt => smSearch chk fuel f c d (substM s alt m') (substV s alt inp)))
      | none => .open_ (.opaque (.sym s.1 s.2))
    | ⟨.stuck w _, _, _⟩ => .open_ w
    | ⟨.live _, _, _⟩ => .open_ .fuel

/-- The claim "`f` maps every member of `c` to a value the check accepts",
searched from one symbol of code `c`. -/
def checkClaim (chk : Val → Bool) (fuel depth : Nat) (f : Tree) (c : Code) : Verdict :=
  smSearch chk fuel f c depth (.run (.known f) (.sym c 0) []) (.sym c 0)

/-- A check is stable for `P` when what it accepts has only instances in `P`,
for typed fillings and answers that are disp's on the value's neutrals. -/
def Stable (chk : Val → Bool) (P : Tree → Prop) : Prop :=
  ∀ v, chk v = true → ∀ σ φ, Typed σ → AnsweredV σ φ v → P (inst σ φ v)

theorem answered_done {σ φ} {v : Val} (h : Answered σ φ (.done v)) : AnsweredV σ φ v :=
  fun p hp => h p (by simpa [SMachine.nbs, SMachine.vals] using hp)

theorem combine_proved : ∀ {vs : List Verdict} {b : Bool}, combine vs = .proved b →
    ∀ v ∈ vs, ∃ b', v = .proved b' ∧ (b = true → b' = true)
  | [], _, _, _, hv => absurd hv List.not_mem_nil
  | v :: vs, b, h, w, hw => by
    cases hv : v <;> cases hc : combine vs <;> simp only [combine, hv, hc, reduceCtorEq] at h
    rename_i b1 b2
    simp only [Verdict.proved.injEq] at h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨b1, hv, fun hb => by subst h; simp_all⟩
    · obtain ⟨b', e, hb'⟩ := combine_proved hc w hw
      exact ⟨b', e, fun hb => hb' (by subst h; simp_all)⟩

theorem combine_refuted : ∀ {vs : List Verdict} {t : Tree}, combine vs = .refuted t →
    .refuted t ∈ vs
  | [], _, h => by simp [combine] at h
  | v :: vs, t, h => by
    cases hv : v <;> cases hc : combine vs <;> simp only [combine, hv, hc, reduceCtorEq] at h
    all_goals first
      | (simp only [Verdict.refuted.injEq] at h; subst h; exact List.mem_cons_self ..)
      | (simp only [Verdict.refuted.injEq] at h; subst h; exact List.mem_cons_of_mem _ (combine_refuted hc))

theorem andFree_proved {a b : Bool} {v : Verdict} (h : andFree a v = .proved b) :
    ∃ b', v = .proved b' ∧ (b = true → a = true ∧ b' = true) := by
  cases v with
  | proved b' =>
    simp only [andFree, Verdict.proved.injEq] at h
    exact ⟨b', rfl, fun hb => by subst h; simp_all⟩
  | _ => simp [andFree] at h

theorem andFree_refuted {a : Bool} {v : Verdict} {t : Tree} (h : andFree a v = .refuted t) :
    v = .refuted t := by
  cases v <;> simp_all [andFree]

theorem onDone_proved {chk fuel f c v calls inp b} (h : onDone chk fuel f c v calls inp = .proved b) :
    chk v = true ∧ (b = true → calls = []) := by
  unfold onDone at h
  split at h
  · simp only [Verdict.proved.injEq] at h
    exact ⟨‹_›, fun hb => by subst h; simpa using hb⟩
  · split at h
    · split at h
      · split at h <;> simp at h
      · simp at h
    · simp at h

theorem onDone_refuted {chk fuel f c v calls inp t} (h : onDone chk fuel f c v calls inp = .refuted t) :
    c.Mem t ∧ ∃ r k, EvalDisp f t r k ∧ chk (.known r) = false := by
  unfold onDone at h
  split at h
  · simp at h
  · split at h
    · rename_i t'
      split at h
      · rename_i r k e
        split at h
        · rename_i hc
          simp only [Verdict.refuted.injEq] at h
          subst h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact ⟨Code.memB_sound hc.2, r, k, runDisp_sound _ _ _ _ _ e, hc.1⟩
        · simp at h
      · simp at h
    · simp at h

/-- **Proved is sound (partial correctness).** If the search proves the
claim from `m`, then for every typed filling and disp's own answers, every
instance of `m` that finishes ends in `P`. The starting state's neutrals must have disp's answers
(`Answered`). -/
theorem smSearch_proved {chk : Val → Bool} {P : Tree → Prop} {fuel : Nat} {f : Tree} {c : Code}
    (hP : Stable chk P) : ∀ (d : Nat) (m : SMachine) (inp : Val) (b : Bool),
    smSearch chk fuel f c d m inp = .proved b → ∀ σ φ, Typed σ → Truthful φ → Answered σ φ m →
    ∀ N R, mSettle (mAdvance (instM σ φ m) N) = .done R → P R
  | 0, _, _, _, h => by simp [smSearch] at h
  | d + 1, m, inp, b, h => by
    intro σ φ hσ hT hAm N R hN
    have hsim := smRun_sim fuel m
    have hcov := smRun_cover fuel m
    simp only [smSearch] at h
    split at h
    · rename_i v k calls e
      rw [e] at hsim hcov
      obtain ⟨h1, h2⟩ := hsim σ φ
      have hC := h2 hT ⟨N, R, hN⟩
      have hR := h1 hC
      have := (hR.done_of hN).2
      simp only [instM, Outcome.machine, mAdvance_done, mSettle_done, Machine.done.injEq] at this
      subst this
      exact hP v (onDone_proved h).1 σ φ hσ (answered_done (answered_cover hcov hAm hC))
    · rename_i s m' k calls e
      rw [e] at hsim hcov
      obtain ⟨h1, h2⟩ := hsim σ φ
      have hC := h2 hT ⟨N, R, hN⟩
      have hR := h1 hC
      have hAm' : Answered σ φ m' := answered_cover hcov hAm hC
      have hN' := (hR.done_of hN).2
      simp only [Outcome.machine] at hN'
      split at h
      · rename_i alts ht
        obtain ⟨b', hc, _⟩ := andFree_proved h
        obtain ⟨alt, ha, σ', hb⟩ := split_cover_alts hσ ht (φ := φ)
        obtain ⟨b'', hbr, _⟩ := combine_proved hc _ (List.mem_map_of_mem ha)
        refine smSearch_proved hP d _ _ _ hbr σ' φ hb.1 hT
          (answered_subst (fresh_freshK m') hb (alts_nbs ht ha) hAm') (N - (k + charges σ φ calls)) R ?_
        rw [split_inst (fresh_freshK m') hb]
        exact hN'
      · simp at h
    · simp at h
    · simp at h

/-- **Proved without calls is total.** If the search proves the claim from `m`
and no branch made a call, every typed instance of `m` whose neutrals have
disp's answers (`Answered`) finishes, in `P`. -/
theorem smSearch_total {chk : Val → Bool} {P : Tree → Prop} {fuel : Nat} {f : Tree} {c : Code}
    (hP : Stable chk P) : ∀ (d : Nat) (m : SMachine) (inp : Val),
    smSearch chk fuel f c d m inp = .proved true → ∀ σ φ, Typed σ → Answered σ φ m →
    ∃ N R, mSettle (mAdvance (instM σ φ m) N) = .done R ∧ P R
  | 0, _, _, h => by simp [smSearch] at h
  | d + 1, m, inp, h => by
    intro σ φ hσ hAm
    have hsim := smRun_sim fuel m
    have hcov := smRun_cover fuel m
    simp only [smSearch] at h
    split at h
    · rename_i v k calls e
      rw [e] at hsim hcov
      obtain ⟨hv, hcalls⟩ := onDone_proved h
      have hc := hcalls rfl
      subst hc
      have hR := (hsim σ φ).1 (answers_nil σ φ)
      exact ⟨_, _, hR.1, hP v hv σ φ hσ (answered_done (answered_cover hcov hAm (answers_nil σ φ)))⟩
    · rename_i s m' k calls e
      rw [e] at hsim hcov
      split at h
      · rename_i alts ht
        obtain ⟨b', hc, hb'⟩ := andFree_proved h
        obtain ⟨hcalls, hb''⟩ := hb' rfl
        have hc0 : calls = [] := by simpa using hcalls
        subst hc0
        subst hb''
        have hR := (hsim σ φ).1 (answers_nil σ φ)
        obtain ⟨alt, ha, σ', hb⟩ := split_cover_alts hσ ht (φ := φ)
        obtain ⟨b'', hbr, hb3⟩ := combine_proved hc _ (List.mem_map_of_mem ha)
        have := hb3 rfl
        subst this
        have hAm' : Answered σ φ m' := answered_cover hcov hAm (answers_nil σ φ)
        obtain ⟨N, R, hN, hPR⟩ := smSearch_total hP d _ _ hbr σ' φ hb.1
          (answered_subst (fresh_freshK m') hb (alts_nbs ht ha) hAm')
        rw [split_inst (fresh_freshK m') hb] at hN
        refine ⟨k + charges σ φ [] + N, R, ?_, hPR⟩
        rw [mAdvance_add, mAdvance_congr hR.1]
        exact hN
      · simp at h
    · simp at h
    · simp at h

/-- **Refuted is a ground rejection.** A refutation names a member of the
domain on which disp's evaluator runs the claim's function to a result the
check rejects. It is a counterexample to the property exactly when the check
is complete for the property on known trees (as `natV`, `boolV`, `eqV` are;
`memV` at an arrow code rejects every known function). -/
theorem smSearch_refuted {chk : Val → Bool} {fuel : Nat} {f : Tree} {c : Code} :
    ∀ (d : Nat) (m : SMachine) (inp : Val) (t : Tree), smSearch chk fuel f c d m inp = .refuted t →
    c.Mem t ∧ ∃ r k, EvalDisp f t r k ∧ chk (.known r) = false
  | 0, _, _, _, h => by simp [smSearch] at h
  | d + 1, m, inp, t, h => by
    simp only [smSearch] at h
    split at h
    · exact onDone_refuted h
    · split at h
      · have hc := combine_refuted (andFree_refuted h)
        obtain ⟨alt, _, e⟩ := List.mem_map.1 hc
        exact smSearch_refuted d _ _ t e
      · simp at h
    · simp at h
    · simp at h

/-! ### The claim -/

/-- The filling that puts `t` at the claim's symbol and a member of each code
everywhere else. -/
def claimFill (c : Code) (t : Tree) : Code → Nat → Tree := upd (fun c' _ => c'.dflt) (c, 0) t

theorem typed_claimFill {c : Code} {t : Tree} (ht : c.Mem t) : Typed (claimFill c t) :=
  typed_upd (fun c _ => Code.mem_dflt c) ht

theorem answered_claim (σ φ) (f : Tree) (c : Code) :
    Answered σ φ (.run (.known f) (.sym c 0) []) := by
  intro p hp
  simp [SMachine.nbs, SMachine.vals, stVals, Val.nbs] at hp

theorem instM_claim (f : Tree) (c : Code) (t : Tree) (φ : Tree → Tree → Tree × Nat) :
    instM (claimFill c t) φ (.run (.known f) (.sym c 0) []) = mStart f t := by
  simp [instM, inst, claimFill, upd, instSt, mStart]

/-- **A proved claim holds** wherever disp's evaluator finishes. -/
theorem checkClaim_proved {chk : Val → Bool} {P : Tree → Prop} {fuel depth : Nat} {f : Tree}
    {c : Code} {b : Bool} (h : checkClaim chk fuel depth f c = .proved b) (hP : Stable chk P)
    {t : Tree} (ht : c.Mem t) {R : Tree} {K : Nat} (hE : EvalDisp f t R K) : P R := by
  have := smSearch_proved hP depth _ _ b h (claimFill c t) dispAns (typed_claimFill ht)
    dispAns_truthful (answered_claim _ _ f c) K R
  rw [instM_claim] at this
  exact this ((evalDisp_iff_reach.1 hE).1)

/-- **A claim proved without calls holds totally**: disp's evaluator finishes
on every member, in `P`. -/
theorem checkClaim_total {chk : Val → Bool} {P : Tree → Prop} {fuel depth : Nat} {f : Tree}
    {c : Code} (h : checkClaim chk fuel depth f c = .proved true) (hP : Stable chk P)
    {t : Tree} (ht : c.Mem t) : ∃ R K, EvalDisp f t R K ∧ P R := by
  obtain ⟨N, R, hN, hPR⟩ := smSearch_total hP depth _ _ h (claimFill c t) dispAns (typed_claimFill ht)
    (answered_claim _ _ f c)
  rw [instM_claim] at hN
  obtain ⟨r, k, hE, _, e⟩ := reach_back N f t [] R hN
  simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at e
  exact ⟨r, k, hE, e ▸ hPR⟩

/-- **A proved claim is a membership.** If the claim "`f` maps every member of
`c` to an accepted value" is proved for a check stable for the code `c'`, then
`f` is a member of `c → c'` (partially correct, the arrow codes' membership),
and so may be supplied for a function hypothesis of that code. -/
theorem checkClaim_mem {chk : Val → Bool} {fuel depth : Nat} {f : Tree} {c c' : Code} {b : Bool}
    (h : checkClaim chk fuel depth f c = .proved b) (hP : Stable chk c'.Mem) :
    Code.Mem (.arr c c') f :=
  fun _ ht _ _ hE => checkClaim_proved h hP ht hE

/-- **A refuted claim has a ground rejection** that re-runs concretely: a member
on which the claim's function answers a tree the check rejects (a counterexample
when the check is complete for the property, as at data codes). -/
theorem checkClaim_refuted {chk : Val → Bool} {fuel depth : Nat} {f : Tree} {c : Code} {t : Tree}
    (h : checkClaim chk fuel depth f c = .refuted t) :
    c.Mem t ∧ ∃ r k, EvalDisp f t r k ∧ chk (.known r) = false :=
  smSearch_refuted depth _ _ t h

/-! ### Checks -/

/-- The base of a code: a quotient's base, repeatedly; any other code itself.
A code has its base's members (`Code.mem_base`). -/
def Code.base : Code → Code
  | .quot b _ => b.base
  | c => c

theorem Code.mem_base : ∀ (c : Code) (t : Tree), c.base.Mem t ↔ c.Mem t
  | .quot b _, t => Code.mem_base b t
  | .nat, _ | .bool, _ | .tree, _ | .arr _ _, _ => Iff.rfl

mutual
/-- `memV` at a base code. -/
def memVB : Code → Val → Bool
  | .tree, _ => true
  | c, .app f a =>
    match nCode f with
    | some (d, c') => c'.base == c && memVB d.base a
    | none => false
  | .nat, .known t => isNatB t
  | .nat, .sym c _ => c.base == .nat
  | .nat, .hfork (.known .leaf) w => memVB .nat w
  | .bool, .known t => t == .leaf || t == .stem .leaf
  | .bool, .sym c _ => c.base == .bool
  | .arr d c, .sym c' _ => c' == .arr d c
  | .arr d c, .nk f => memVB (.arr d c) f
  | _, _ => false
termination_by structural _ v => v

/-- **The arrow code of a callable value**, as `(domain, codomain)`: a function
symbol's code; `nk f`'s, which is `f`'s; and, for a call answer `h x` with `h`
of arrow code `d → c` and `x` accepted at `d`, the arrow code that is `c`'s base
(a curried hypothesis: the answer of its first call is itself a function). -/
def nCode : Val → Option (Code × Code)
  | .sym (.arr d c) _ => some (d, c)
  | .nk f => nCode f
  | .app f a =>
    match nCode f with
    | some (d, c) =>
      if memVB d.base a then
        match c.base with
        | .arr d' c' => some (d', c')
        | _ => none
      else none
    | none => none
  | _ => none
termination_by structural v => v
end

/-- "Is a member of the code": at `Tree` every value; at `Nat` known naturals,
`Nat` symbols and `succ` of an accepted value; at `Bool` the two known
booleans and `Bool` symbols; at an arrow code a symbol of that code, or `nk f`
with `f` accepted there; at a quotient, what its base accepts (a symbol of a
quotient over `Nat` is a natural). At every code, **the arrow rule** (the
confirmer's `judge_as`): a neutral `h x` whose head has arrow code `d → c`
(`nCode`: a function symbol, `nk f`, or itself an accepted call answer of a
curried hypothesis) is accepted at `c` (or any code with `c`'s base) when `x` is
accepted at `d`. -/
def memV (c : Code) (v : Val) : Bool := memVB c.base v

/-- "Is a natural". -/
def natV : Val → Bool := memV .nat

/-- "Is a boolean". -/
def boolV : Val → Bool := memV .bool

/-- "Is the tree `t`". -/
def eqV (t : Tree) (v : Val) : Bool := v == .known t

/-- `kfree` keeps membership in an arrow code: it computes what the function
computes. -/
theorem Code.mem_arr_kfree {d c : Code} {t : Tree} (h : Code.Mem (.arr d c) t) :
    Code.Mem (.arr d c) (kfree t) :=
  fun x hx r k hE => h x hx r k ((kfree_eval t x r k).1 hE)

/-- A code whose base is an arrow code has that arrow code's members. -/
theorem Code.mem_of_base_arr {c d' c' : Code} (e : c.base = .arr d' c') {t : Tree} (h : c.Mem t) :
    Code.Mem (.arr d' c') t := by
  rw [← e]; exact (Code.mem_base c t).2 h

/-- **The arrow rule is sound, curried hypotheses included**: an accepted value
is a member, and a value with an arrow code (`nCode`) is a member of it, for
typed fillings and answers that are disp's on the value's neutrals. -/
theorem memVB_nCode_sound {σ φ} (hσ : Typed σ) (v : Val) :
    (∀ (c : Code), memVB c v = true → AnsweredV σ φ v → c.Mem (inst σ φ v)) ∧
    (∀ (d c : Code), nCode v = some (d, c) → AnsweredV σ φ v → Code.Mem (.arr d c) (inst σ φ v)) := by
  induction v with
  | known t =>
    refine ⟨fun c h _ => ?_, fun d c h _ => by simp [nCode] at h⟩
    cases c with
    | nat => show IsNat t; exact isNatB_iff.1 (by simpa [memVB] using h)
    | bool => show t = .leaf ∨ t = .stem .leaf; simpa [memVB] using h
    | tree => trivial
    | _ => simp [memVB] at h
  | sym c' n =>
    refine ⟨fun c h _ => ?_, fun d c h _ => ?_⟩
    · cases c with
      | tree => trivial
      | nat =>
        simp only [memVB, beq_iff_eq] at h
        have := (Code.mem_base c' _).2 (hσ c' n); rw [h] at this; exact this
      | bool =>
        simp only [memVB, beq_iff_eq] at h
        have := (Code.mem_base c' _).2 (hσ c' n); rw [h] at this; exact this
      | arr _ _ => simp only [memVB, beq_iff_eq] at h; subst h; exact hσ _ n
      | quot _ _ => simp [memVB] at h
    · cases c' with
      | arr d' c'' =>
        simp only [nCode, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hσ _ n
      | _ => simp [nCode] at h
  | hstem a _ =>
    refine ⟨fun c h _ => ?_, fun d c h _ => by simp [nCode] at h⟩
    cases c <;> simp [memVB] at h; trivial
  | hfork a w _ ihw =>
    refine ⟨fun c h hA => ?_, fun d c h _ => by simp [nCode] at h⟩
    cases c with
    | tree => trivial
    | nat =>
      cases a with
      | known t =>
        cases t with
        | leaf =>
          exact IsNat.succ (ihw.1 .nat (by simpa [memVB] using h)
            (fun p hp => hA p (by simp [Val.nbs, hp])))
        | _ => simp [memVB] at h
      | _ => simp [memVB] at h
    | _ => simp [memVB] at h
  | app f a ihf iha =>
    -- the call's answer, by `f`'s arrow code and `a`'s membership in its domain
    have key : ∀ d c', nCode f = some (d, c') → memVB d.base a = true → AnsweredV σ φ (.app f a) →
        c'.Mem (inst σ φ (.app f a)) := by
      intro d c' hf hd hA
      have hF := ihf.2 d c' hf (fun p hp => hA p (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
      have hX := iha.1 d.base hd (fun p hp => hA p (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
      exact hF _ ((Code.mem_base d _).1 hX) _ _ (hA _ (List.mem_cons_self ..))
    refine ⟨fun c h hA => ?_, fun d c h hA => ?_⟩
    · cases c with
      | tree => trivial
      | _ =>
        cases hf : nCode f with
        | none => simp [memVB, hf] at h
        | some p =>
          obtain ⟨d, c'⟩ := p
          simp only [memVB, hf, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨e, hd⟩ := h
          rw [← e]; exact (Code.mem_base c' _).2 (key d c' hf hd hA)
    · cases hf : nCode f with
      | none => simp [nCode, hf] at h
      | some p =>
        obtain ⟨d0, c0⟩ := p
        simp only [nCode, hf] at h
        split at h
        · rename_i hd
          split at h
          · rename_i d' c' e
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact Code.mem_of_base_arr e (key d0 c0 hf hd hA)
          · simp at h
        · simp at h
  | nk f ih =>
    refine ⟨fun c h hA => ?_, fun d c h hA => ?_⟩
    · cases c with
      | tree => trivial
      | arr d c => exact Code.mem_arr_kfree (ih.1 _ (by simpa [memVB] using h) hA)
      | _ => simp [memVB] at h
    · exact Code.mem_arr_kfree (ih.2 d c (by simpa [nCode] using h) hA)

theorem memVB_sound {σ φ} (hσ : Typed σ) (v : Val) :
    ∀ (c : Code), memVB c v = true → AnsweredV σ φ v → c.Mem (inst σ φ v) :=
  (memVB_nCode_sound hσ v).1

theorem memV_sound {σ φ} (hσ : Typed σ) (v : Val) (c : Code) (h : memV c v = true)
    (hA : AnsweredV σ φ v) : c.Mem (inst σ φ v) :=
  (Code.mem_base c _).1 (memVB_sound hσ v c.base h hA)

/-- **Membership checks are stable**, the arrow rule included: an accepted
neutral `h x` is a member wherever disp's answer on its call is used, since
`h` is partially correct on members of its domain. -/
theorem memV_stable (c : Code) : Stable (memV c) c.Mem :=
  fun v h _ _ hσ hA => memV_sound hσ v c h hA

theorem natV_stable : Stable natV IsNat := memV_stable .nat

theorem boolV_stable : Stable boolV (Code.Mem .bool) := memV_stable .bool

theorem eqV_stable (t : Tree) : Stable (eqV t) (· = t) := by
  intro v h σ φ _ _
  simp only [eqV, beq_iff_eq] at h
  subst h; rfl

theorem eqV_known {t r : Tree} (h : eqV t (.known r) = false) : r ≠ t := by
  intro e; subst e; simp [eqV] at h

/-! ## Examples: the walk_with bugs, closed by construction -/

/-- `f`, as compiled here, on a `Nat` symbol. -/
def twoRun : SMachine := .run (.known twoT) (.sym .nat 0) []

/-- Where the run of `f` on the symbol `h` waits: `△ h 2` delivered into an S
frame, whose K-discard test reads `h`, the head child. -/
def twoNeed : SMachine := .ret (.hfork (.sym .nat 0) (.known twoD)) [.s (.known twoD) (.sym .nat 0)]

/-- **`f` (compiled here), symbolically.** The machine needs `h` after four dispatches,
at the K-discard test on `△ h 2`; it never reads an encoding of `h`. Resumed
with `h := zero` it answers `2` with no further dispatch (the discard), so
`f zero = 2` at count `4`; resumed with `h := succ n'` it answers `zero` after
three more, count `7`, for every `n'`. -/
theorem twoT_symbolic :
    smRun 30 twoRun = ⟨.need (.nat, 0) twoNeed, 4, []⟩ ∧
    freshK twoNeed = 1 ∧
    smRun 30 (substM (.nat, 0) (.known .leaf) twoNeed) = ⟨.live (.done (.known twoD)), 0, []⟩ ∧
    smRun 30 (substM (.nat, 0) (.hfork (.known .leaf) (.sym .nat 1)) twoNeed) =
      ⟨.live (.done (.known .leaf)), 3, []⟩ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The succ branch stands for every successor, at one count: disp's
evaluator runs the resumed state of every `succ n'` to `zero` in three steps. -/
theorem twoT_succ_uniform (n' : Tree) (φ : Tree → Tree → Tree × Nat) :
    MReach (instM (fun _ _ => n') φ (substM (.nat, 0) (.hfork (.known .leaf) (.sym .nat 1)) twoNeed))
      3 (.done .leaf) := by
  have h := smRun_uniform (n := 30)
    (m := substM (.nat, 0) (.hfork (.known .leaf) (.sym .nat 1)) twoNeed)
    (by rw [twoT_symbolic.2.2.2]) (fun _ _ => n') φ
  rw [twoT_symbolic.2.2.2] at h
  exact h

/-- The same shape at the head: `△ h 2` applied, as disp's walker met it. -/
theorem head_needs :
    (smStep (.run (.hfork (.sym .nat 0) (.known twoD)) (.known oneD) [])).out =
      .need (.nat, 0) (.run (.hfork (.sym .nat 0) (.known twoD)) (.known oneD) []) := by
  decide

/-- **The search refutes `∀ n, f n = zero` with the ground witness `zero`, and
proves `f : Nat → Nat`** (without calls, so totally). -/
theorem twoT_checks :
    checkClaim (eqV .leaf) 30 3 twoT .nat = .refuted .leaf ∧
    checkClaim natV 30 3 twoT .nat = .proved true := by
  refine ⟨by decide, by decide⟩

/-- So `f` maps every natural to a natural. -/
theorem twoT_nat {n : Tree} (hn : IsNat n) : ∃ r k, EvalDisp twoT n r k ∧ IsNat r :=
  checkClaim_total twoT_checks.2 natV_stable hn

/-- And `f zero` is not `zero`: the counterexample re-runs concretely. -/
theorem twoT_not_zero : ∃ r k, EvalDisp twoT .leaf r k ∧ r ≠ .leaf := by
  obtain ⟨_, r, k, h, hc⟩ := checkClaim_refuted twoT_checks.1
  exact ⟨r, k, h, eqV_known hc⟩

/-- `bad` (compiled here) is refuted as `Nat → Nat` on `zero`, where it answers a stem;
`λh. △ h △ △` is proved `zero` on every natural, and refuted on all trees
(on `△ △`). -/
theorem split_examples :
    checkClaim natV 30 3 badT .nat = .refuted .leaf ∧
    checkClaim (eqV .leaf) 30 3 zeroT .nat = .proved true ∧
    checkClaim (eqV .leaf) 30 3 zeroT .tree = .refuted (.stem .leaf) := by
  refine ⟨by decide, by decide, by decide⟩

/-- A function hypothesis: `λh. △ (h △) (h △)` with each call through `callT`
runs symbolically to `△ (h △) (h △)` in twelve dispatches and two calls made at
the C fast-path test. -/
theorem twiceFork_symbolic :
    smRun 50 (.run (.known twiceFork) (.sym (.arr .nat .nat) 0) []) =
      ⟨.live (.done (.hfork (.app (.sym (.arr .nat .nat) 0) (.known .leaf))
        (.app (.sym (.arr .nat .nat) 0) (.known .leaf)))), 12,
       [⟨.sym (.arr .nat .nat) 0, .known .leaf, true⟩, ⟨.sym (.arr .nat .nat) 0, .known .leaf, true⟩]⟩ := by
  decide

/-- **Its cost, for every hypothesis**: `12 + 2 · kc g m`, where `g △` costs
`m`, as `Tree.twiceFork_cost` has it from the sealed walker. -/
theorem twiceFork_cost_sym (g : Tree) (φ : Tree → Tree → Tree × Nat)
    (hg : EvalDisp g .leaf (φ g .leaf).1 (φ g .leaf).2) :
    EvalDisp twiceFork g (.fork (φ g .leaf).1 (φ g .leaf).1) (12 + 2 * kc g (φ g .leaf).2) := by
  have hA : Answers (fun _ _ => g) φ
      [⟨.sym (.arr .nat .nat) 0, .known .leaf, true⟩, ⟨.sym (.arr .nat .nat) 0, .known .leaf, true⟩] := by
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> exact hg
  have := smRun_evalDisp twiceFork_symbolic hA
  simp only [charges, charge, SCall.F, SCall.X, inst, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, ite_true] at this
  rw [show 12 + 2 * kc g (φ g .leaf).2 = 12 + (kc g (φ g .leaf).2 + (kc g (φ g .leaf).2 + 0)) by omega]
  exact this

/-! ## The same programs as disp's compiler builds them -/

/-- disp's compiled `{h} => t h (t t (t t t)) (t t t)` (read from disp's
`--print` at `origin/main`, 14 Oct 2026; disp's compiler eta-reduces). -/
def dispF : Tree :=
  .fork (.stem (.fork (.stem .leaf) (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))) (.fork .leaf (.fork .leaf .leaf))
/-- disp's compiled `{h} => t h (t (t t (t t t))) (t t t)`. -/
def dispBad : Tree :=
  .fork (.stem (.fork (.stem .leaf) (.fork .leaf (.stem (.fork .leaf (.fork .leaf .leaf)))))) (.fork .leaf (.fork .leaf .leaf))
/-- disp's compiled `{h} => t h t t`. -/
def dispZeroT : Tree := .fork (.stem (.fork (.stem .leaf) (.fork .leaf .leaf))) (.fork .leaf .leaf)

/-- **disp's own trees.** `f` answers `2` on `zero` in two steps and `zero` on
`one` in five; symbolically it needs `h` after two dispatches, at the K-discard
test on `△ h 2` delivered to an S frame; the verdicts are those of the trees
compiled here. -/
theorem disp_compiled_examples :
    runDisp 50 dispF .leaf = some (twoD, 2) ∧ runDisp 50 dispF oneD = some (.leaf, 5) ∧
    (smRun 30 (.run (.known dispF) (.sym .nat 0) [])).steps = 2 ∧
    checkClaim (eqV .leaf) 30 3 dispF .nat = .refuted .leaf ∧
    checkClaim natV 30 3 dispF .nat = .proved true ∧
    checkClaim natV 30 3 dispBad .nat = .refuted .leaf ∧
    checkClaim (eqV .leaf) 30 3 dispZeroT .nat = .proved true ∧
    checkClaim (eqV .leaf) 30 3 dispZeroT .tree = .refuted (.stem .leaf) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩


/-! ## The identity rule and the arrow rule, on disp's own trees -/

/-- disp's identity `{x} => x`, compiled to the triage `△ (△ △ △) △`. -/
def dispI : Tree := .fork (.fork .leaf .leaf) .leaf

/-- disp's `{f} => f t`, compiled to `S I (K t)`, that is `△ (△ I) (△ △ △)`
(read from disp's compiler at `a1e0f07`, 16 Oct 2026). -/
def dispApply : Tree := .fork (.stem dispI) (.fork .leaf .leaf)

/-- disp's `{f} => f (t t)`, compiled to `△ (△ I) (△ △ (△ △))`. -/
def dispApplyStem : Tree := .fork (.stem dispI) (.fork .leaf (.stem .leaf))

/-- A `Nat → Nat` symbol. -/
def fNN : Val := .sym (.arr .nat .nat) 0

/-- **The identity on a `Nat` symbol needs no split**: it passes the symbol
through in one dispatch, and `I : Nat → Nat` is proved at depth one (a single
run, no split), without calls. -/
theorem dispI_symbolic :
    smRun 10 (.run (.known dispI) (.sym .nat 0) []) = ⟨.live (.done (.sym .nat 0)), 1, []⟩ ∧
    smRun 10 (.run (.known dispI) fNN []) = ⟨.live (.done fNN), 1, []⟩ ∧
    checkClaim natV 10 1 dispI .nat = .proved true := by
  decide

/-- **`{f} => f t` on a function symbol is no longer stuck.** The S step
schedules `I f` (one dispatch), the identity passes `f` through (one
dispatch), and the K-discard test meets `f` with the second branch `K t`: `f`
is called on `t`, charged `kc`. The claim "`{f} => f t` maps every
`f : Nat → Nat` to a Nat" is then proved by the arrow rule, with a call. -/
theorem dispApply_symbolic :
    smRun 10 (.run (.known dispApply) fNN []) =
      ⟨.live (.done (.app fNN (.known .leaf))), 2, [⟨fNN, .known .leaf, true⟩]⟩ ∧
    checkClaim natV 10 1 dispApply (.arr .nat .nat) = .proved false := by
  decide

/-- Its cost for every function: `2 + kc g m`, where `g △` costs `m`: a `g`
written `△ △ w` is discarded at the K-discard test and costs nothing more. -/
theorem dispApply_cost (g : Tree) (φ : Tree → Tree → Tree × Nat)
    (hg : EvalDisp g .leaf (φ g .leaf).1 (φ g .leaf).2) :
    EvalDisp dispApply g (φ g .leaf).1 (2 + kc g (φ g .leaf).2) := by
  have hA : Answers (fun _ _ => g) φ [⟨fNN, .known .leaf, true⟩] := answers_single.2 hg
  have := smRun_evalDisp dispApply_symbolic.1 hA
  simpa [charges, charge, SCall.F, SCall.X, inst, fNN] using this

/-- Concretely: on the identity, `2 + 1` (it is not written `△ △ w`); on the
constant function `△ △ 2`, `2` (discarded at the K-discard test). -/
theorem dispApply_runs :
    runDisp 20 dispApply dispI = some (.leaf, 3) ∧
    runDisp 20 dispApply (.fork .leaf twoD) = some (twoD, 2) := by
  decide

/-- **`{f} => f t` maps every `f : Nat → Nat` to a Nat**, in the
partial-correctness reading of both the hypothesis and the verdict: for every
`g` that answers a natural on every natural on which it finishes, wherever
disp's evaluator finishes `{f} => f t` on `g`, its answer is a natural. (The
proof made a call, so it is not a termination claim: `g` may diverge on `t`.)
-/
theorem dispApply_nat {g R : Tree} {K : Nat} (hg : Code.Mem (.arr .nat .nat) g)
    (hE : EvalDisp dispApply g R K) : IsNat R :=
  checkClaim_proved dispApply_symbolic.2 natV_stable hg hE

/-- The same, as a membership: `{f} => f t` is a member of `(Nat → Nat) → Nat`. -/
theorem dispApply_mem : Code.Mem (.arr (.arr .nat .nat) .nat) dispApply :=
  checkClaim_mem dispApply_symbolic.2 (memV_stable .nat)

/-- The arrow rule judges the argument at the domain and asks the codomain to
be the check's code; a call answer can be an argument. -/
theorem memV_examples :
    memV .nat (.app fNN (.hfork (.known .leaf) (.sym .nat 2))) = true ∧
    memV .nat (.app fNN (.sym .bool 2)) = false ∧
    memV .bool (.app (.sym (.arr .tree .bool) 1) (.app fNN (.known .leaf))) = true ∧
    memV (.arr .nat .nat) fNN = true := by
  decide

/-- The identity answers its argument in one dispatch. -/
theorem dispI_eval (x : Tree) : EvalDisp dispI x x 1 := by
  cases x with
  | leaf => exact .tleaf _ _ _
  | stem u => exact .tstem (.leaf u)
  | fork u v => exact .tfork (.leaf u) (.stem u v)

/-- The identity is a member of every `c → c`. -/
theorem dispI_mem (c : Code) : Code.Mem (.arr c c) dispI := fun x hx r _ h => by
  obtain ⟨rfl, _⟩ := (dispI_eval x).det h
  exact hx

/-- **False higher-order claims are not proved.** "`{f} => f t` answers zero
on every `f : Nat → Nat`" and "`{f} => f t` answers a Nat on every
`f : Nat → Bool`" are rejected at the call answer (its code is not the
check's), and "`{f} => f (t t)` answers a Nat on every `f : Nat → Nat`" is
rejected because the argument `△ △` is not judged a Nat. All three end `Open`
(the input is a function symbol, never a ground member). The last is false:
the identity is a `Nat → Nat` member, and on it `{f} => f (t t)` answers
`△ △`, which is not a Nat. -/
theorem higher_order_open :
    checkClaim (eqV .leaf) 10 3 dispApply (.arr .nat .nat) =
      .open_ (.rejected (.app fNN (.known .leaf))) ∧
    checkClaim natV 10 3 dispApply (.arr .nat .bool) =
      .open_ (.rejected (.app (.sym (.arr .nat .bool) 0) (.known .leaf))) ∧
    checkClaim natV 10 3 dispApplyStem (.arr .nat .nat) =
      .open_ (.rejected (.app fNN (.known (.stem .leaf)))) := by
  decide

/-- The witness that the last claim is false. -/
theorem dispApplyStem_false :
    Code.Mem (.arr .nat .nat) dispI ∧ EvalDisp dispApplyStem dispI (.stem .leaf) 3 ∧
      ¬ IsNat (.stem .leaf) :=
  ⟨dispI_mem .nat, runDisp_sound 20 _ _ _ _ (by decide), fun h => by cases h⟩

/-! ## The K split: `{f} => f (f t)` -/

/-- disp's `{f} => f (f t)`, compiled to `S I (S I (K t))`, that is
`△ (△ I) dispApply`. -/
def dispTwice : Tree := .fork (.stem dispI) dispApply

/-- Where the run of `{f} => f (f t)` on a function symbol waits: `f`
delivered into the S frame of the outer step, whose K-discard test meets `f`
with the second branch `S I (K t)`, not a constant function. -/
def twiceNeed : SMachine := .ret fNN [.s (.known dispApply) fNN]

/-- **`{f} => f (f t)` on a function symbol is split, not stuck.** After two
dispatches (`S`, then the identity) the K-discard test meets `f` with a second
branch that is not written `△ △ u`, so `f` is needed. The K split
(`Code.alts`) gives two branches. On `f := △ △ w` (with `w` a `Nat` symbol)
the test discards to `w`, with no further dispatch and no call. On
`f := nk f'` (not written `△ △ w`) the test is decided the other way, and the
run takes two more dispatches (the inner `S I (K t)`) and two calls, `f' t`
and `f' (f' t)`, at their full cost. The claim "`{f} => f (f t)` maps every
`f : Nat → Nat` to a Nat" is proved at depth two (one split), with calls. -/
theorem dispTwice_symbolic :
    smRun 20 (.run (.known dispTwice) fNN []) = ⟨.need (.arr .nat .nat, 0) twiceNeed, 2, []⟩ ∧
    freshK twiceNeed = 1 ∧
    Code.alts (.arr .nat .nat) 1 =
      some [.hfork (.known .leaf) (.sym .nat 1), .nk (.sym (.arr .nat .nat) 1)] ∧
    smRun 20 (substM (.arr .nat .nat, 0) (.hfork (.known .leaf) (.sym .nat 1)) twiceNeed) =
      ⟨.live (.done (.sym .nat 1)), 0, []⟩ ∧
    smRun 20 (substM (.arr .nat .nat, 0) (.nk (.sym (.arr .nat .nat) 1)) twiceNeed) =
      ⟨.live (.done (.app (.nk (.sym (.arr .nat .nat) 1))
        (.app (.nk (.sym (.arr .nat .nat) 1)) (.known .leaf)))), 2,
       [⟨.nk (.sym (.arr .nat .nat) 1), .known .leaf, false⟩,
        ⟨.nk (.sym (.arr .nat .nat) 1), .app (.nk (.sym (.arr .nat .nat) 1)) (.known .leaf), false⟩]⟩ ∧
    checkClaim natV 20 2 dispTwice (.arr .nat .nat) = .proved false := by
  decide

/-- The two branches, each run from the start: on `△ △ w`, two dispatches; on
a function not written `△ △ w`, four dispatches and the two calls. -/
theorem dispTwice_branches :
    smRun 20 (.run (.known dispTwice) (.hfork (.known .leaf) (.sym .nat 1)) []) =
      ⟨.live (.done (.sym .nat 1)), 2, []⟩ ∧
    smRun 20 (.run (.known dispTwice) (.nk (.sym (.arr .nat .nat) 1)) []) =
      ⟨.live (.done (.app (.nk (.sym (.arr .nat .nat) 1))
        (.app (.nk (.sym (.arr .nat .nat) 1)) (.known .leaf)))), 4,
       [⟨.nk (.sym (.arr .nat .nat) 1), .known .leaf, false⟩,
        ⟨.nk (.sym (.arr .nat .nat) 1), .app (.nk (.sym (.arr .nat .nat) 1)) (.known .leaf), false⟩]⟩ := by
  decide

/-- **The cost on the first branch**: on every constant function `△ △ w`,
`{f} => f (f t)` answers `w` at count two, one count for all `w`. -/
theorem dispTwice_cost_k (w : Tree) : EvalDisp dispTwice (.fork .leaf w) w 2 :=
  smRun_evalDisp_uniform dispTwice_branches.1 (fun _ _ => w) dispAns

/-- **The cost on the second branch**: on every `g` not written `△ △ w`,
`{f} => f (f t)` answers `g (g t)` at count `4 + m₁ + m₂`, where `g t` costs
`m₁` and `g (g t)` costs `m₂`. -/
theorem dispTwice_cost_nk (g : Tree) (hk : isKLit g = false) (φ : Tree → Tree → Tree × Nat)
    (h1 : EvalDisp g .leaf (φ g .leaf).1 (φ g .leaf).2)
    (h2 : EvalDisp g (φ g .leaf).1 (φ g (φ g .leaf).1).1 (φ g (φ g .leaf).1).2) :
    EvalDisp dispTwice g (φ g (φ g .leaf).1).1 (4 + ((φ g .leaf).2 + (φ g (φ g .leaf).1).2)) := by
  have e : kfree g = g := kfree_of_not hk
  have hA : Answers (fun _ _ => g) φ
      [⟨.nk (.sym (.arr .nat .nat) 1), .known .leaf, false⟩,
       ⟨.nk (.sym (.arr .nat .nat) 1), .app (.nk (.sym (.arr .nat .nat) 1)) (.known .leaf), false⟩] := by
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · simpa [SCall.F, SCall.X, inst, e] using h1
    · simpa [SCall.F, SCall.X, inst, e] using h2
  have := smRun_evalDisp dispTwice_branches.2 hA
  simpa [charges, charge, SCall.F, SCall.X, inst, e] using this

/-- Concretely: on the identity, `4 + 1 + 1`; on the constant function
`△ △ 2`, `2`. -/
theorem dispTwice_runs :
    runDisp 30 dispTwice dispI = some (.leaf, 6) ∧
    runDisp 30 dispTwice (.fork .leaf twoD) = some (twoD, 2) := by
  decide

/-- **`{f} => f (f t)` maps every `f : Nat → Nat` to a Nat** (partial
correctness, as for `{f} => f t`). -/
theorem dispTwice_nat {g R : Tree} {K : Nat} (hg : Code.Mem (.arr .nat .nat) g)
    (hE : EvalDisp dispTwice g R K) : IsNat R :=
  checkClaim_proved dispTwice_symbolic.2.2.2.2.2 natV_stable hg hE

/-- The same, as a membership of `(Nat → Nat) → Nat`. -/
theorem dispTwice_mem : Code.Mem (.arr (.arr .nat .nat) .nat) dispTwice :=
  checkClaim_mem dispTwice_symbolic.2.2.2.2.2 (memV_stable .nat)

/-- False claims about `{f} => f (f t)` stay `Open`: "it answers zero" (the
constant function `△ △ 1` answers `1`, a member of `Nat → Nat`), and "it
answers a Nat on every `f : Nat → Bool`" (rejected on both branches' answers,
first on the constant branch). -/
theorem dispTwice_open :
    checkClaim (eqV .leaf) 20 3 dispTwice (.arr .nat .nat) = .open_ (.rejected (.sym .nat 1)) ∧
    checkClaim natV 20 3 dispTwice (.arr .nat .bool) = .open_ (.rejected (.sym .bool 1)) ∧
    Code.Mem (.arr .nat .nat) (.fork .leaf oneD) ∧
    EvalDisp dispTwice (.fork .leaf oneD) oneD 2 ∧ oneD ≠ .leaf := by
  refine ⟨by decide, by decide, ?_, dispTwice_cost_k oneD, by decide⟩
  intro x _ r k h
  obtain ⟨rfl, _⟩ := h.det (.k oneD x)
  exact IsNat.succ IsNat.zero

/-! ## Curried hypotheses: `{f} => f t t` -/

/-- disp's `{f} => f t t`, that is `(f t) t`, compiled as disp compiles
applications (eta-reduced bracket abstraction, `{f} => f t` being
`S I (K t)`): `S (S I (K t)) (K t)`. -/
def dispCurry : Tree := .fork (.stem dispApply) (.fork .leaf .leaf)

/-- `{f} => f t (t t)`, compiled the same way: `S (S I (K t)) (K (t t))`. -/
def dispCurryStem : Tree := .fork (.stem dispApply) (.fork .leaf (.stem .leaf))

/-- A `Nat → Nat → Nat` symbol. -/
def fNNN : Val := .sym (.arr .nat (.arr .nat .nat)) 0

/-- **A curried hypothesis applied twice.** The inner `S I (K t)` calls `f` on
`t` at the K-discard test; the answer `f t` is a call answer, which the outer
S step's K-discard test meets with the second branch `K t`, so it is called in
turn: the run ends at `(f t) t` after three dispatches and two calls, each
charged `kc`. The arrow rule judges `f t` at `Nat → Nat` (its head has code
`Nat → (Nat → Nat)` and `t` is a Nat) and then `(f t) t` at `Nat`, so the claim
"`{f} => f t t` maps every `f : Nat → Nat → Nat` to a Nat" is proved, with
calls, at depth one. -/
theorem dispCurry_symbolic :
    smRun 20 (.run (.known dispCurry) fNNN []) =
      ⟨.live (.done (.app (.app fNNN (.known .leaf)) (.known .leaf))), 3,
       [⟨fNNN, .known .leaf, true⟩, ⟨.app fNNN (.known .leaf), .known .leaf, true⟩]⟩ ∧
    nCode (.app fNNN (.known .leaf)) = some (.nat, .nat) ∧
    checkClaim natV 20 1 dispCurry (.arr .nat (.arr .nat .nat)) = .proved false := by
  decide

/-- Its cost for every function: `3 + kc g m₁ + kc (g t) m₂`, where `g t`
costs `m₁` and `(g t) t` costs `m₂`. -/
theorem dispCurry_cost (g : Tree) (φ : Tree → Tree → Tree × Nat)
    (h1 : EvalDisp g .leaf (φ g .leaf).1 (φ g .leaf).2)
    (h2 : EvalDisp (φ g .leaf).1 .leaf (φ (φ g .leaf).1 .leaf).1 (φ (φ g .leaf).1 .leaf).2) :
    EvalDisp dispCurry g (φ (φ g .leaf).1 .leaf).1
      (3 + (kc g (φ g .leaf).2 + kc (φ g .leaf).1 (φ (φ g .leaf).1 .leaf).2)) := by
  have hA : Answers (fun _ _ => g) φ
      [⟨fNNN, .known .leaf, true⟩, ⟨.app fNNN (.known .leaf), .known .leaf, true⟩] := by
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact h1
    · exact h2
  have := smRun_evalDisp dispCurry_symbolic.1 hA
  simpa [charges, charge, SCall.F, SCall.X, inst, fNNN] using this

/-- **`{f} => f t t` maps every `f : Nat → Nat → Nat` to a Nat** (partial
correctness: `f` and `f t` may diverge). -/
theorem dispCurry_nat {g R : Tree} {K : Nat} (hg : Code.Mem (.arr .nat (.arr .nat .nat)) g)
    (hE : EvalDisp dispCurry g R K) : IsNat R :=
  checkClaim_proved dispCurry_symbolic.2.2 natV_stable hg hE

/-- The arrow rule on curried answers: `f t` is accepted at `Nat → Nat`, and
`(f t) x` at `Nat` exactly when `x` is accepted at `Nat`. -/
theorem memV_curried :
    memV (.arr .nat .nat) (.app fNNN (.known .leaf)) = true ∧
    memV .nat (.app (.app fNNN (.known .leaf)) (.sym .nat 3)) = true ∧
    memV .nat (.app (.app fNNN (.known .leaf)) (.sym .bool 3)) = false ∧
    memV .nat (.app (.app fNNN (.known (.stem .leaf))) (.known .leaf)) = false ∧
    memV .nat (.app fNNN (.known .leaf)) = false := by
  decide

/-- **False curried claims stay `Open`.** "`{f} => f t (t t)` answers a Nat on
every `f : Nat → Nat → Nat`" is rejected (the second argument `△ △` is not a
Nat), and it is false: on `K I`, a member, it answers `△ △`. "`{f} => f t t`
answers a Nat on every `f : Nat → Nat → Bool`" and "on every `f : Nat → Nat`"
are rejected at the codomain. -/
theorem curried_open :
    checkClaim natV 20 3 dispCurryStem (.arr .nat (.arr .nat .nat)) =
      .open_ (.rejected (.app (.app fNNN (.known .leaf)) (.known (.stem .leaf)))) ∧
    checkClaim natV 20 3 dispCurry (.arr .nat (.arr .nat .bool)) =
      .open_ (.rejected (.app (.app (.sym (.arr .nat (.arr .nat .bool)) 0) (.known .leaf)) (.known .leaf))) ∧
    checkClaim natV 20 3 dispCurry (.arr .nat .nat) =
      .open_ (.rejected (.app (.app fNN (.known .leaf)) (.known .leaf))) := by
  decide

/-- The witness that the first claim is false: `K I` is a member of
`Nat → Nat → Nat`, and `{f} => f t (t t)` answers `△ △` on it. -/
theorem dispCurryStem_false :
    Code.Mem (.arr .nat (.arr .nat .nat)) (.fork .leaf dispI) ∧
    EvalDisp dispCurryStem (.fork .leaf dispI) (.stem .leaf) 4 ∧ ¬ IsNat (.stem .leaf) := by
  refine ⟨fun x _ r k h => ?_, runDisp_sound 30 _ _ _ _ (by decide), fun h => by cases h⟩
  obtain ⟨rfl, _⟩ := h.det (.k dispI x)
  exact dispI_mem .nat

end SymM
end Tree
end TreeCalculus

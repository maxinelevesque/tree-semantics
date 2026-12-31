/-
# Termination of the induction search

The induction search (`SymInduction.inSearch`) runs the claim's machine on
each branch's input, splits what a run needs or what the check rejects, and
stops at a depth and a fuel. The search is a bounded function, so it always
returns; "terminates" here means that, at every fuel above a bound, its verdict
is the same at every larger depth and is neither "out of depth" nor "out of
fuel"; across fuels, proofs and refutations are kept, while an `Open` verdict
may change (a ground rejection may become a refutation). This is shown,
with the depth and the fuel computed from the step, for a class of steps named
structural after the case they are meant for (the class is defined by runs and
imposes no decrease on the recursive call); and some members of the `nat_rec`
class are shown to be out of fuel at every fuel budget, which is why
`natRec_sound` transfers one schematic search instead of searching each
member.

Depth. One level of the search is either a leaf of the search tree, whose
verdict is read off the run (`inStep` is `none`), or a split of a symbol of the
input (`inSearch_split`). A search that closes after `n` nested splits
(`Closes`) has at every depth above `n` the verdict it has at depth `n + 1`,
and that verdict is never "out of depth" (`Closes.stable`). Over `Nat` the
search tree is a spine: the input at level `j` is `succ^j n`; splitting `n`
hangs the ground natural `j` off the level (a leaf, with no symbol to split)
and goes on with `succ^(j+1) n'`. So if the spine's run at level `L` neither
needs its symbol nor is rejected, the search closes after `L` splits: one split
per constructor level the step inspects, the same for every input
(`spine_closes`). Over any domain the same holds of the search tree's frontier
after `L` splits, a finite list (`frontier`, `closes_of_frontier`); over
`Tree` a split has three alternatives.

Fuel. A step's one-layer cost `B` bounds the concrete steps of the step
applied to a constant function, standing for the recursion, and then to any
member of the domain (`StepCost`). Each branch's start state, with the token
filled by that function, has such a run as an instance, so `smRun_fuel`
(`SymReverse`) turns `B` into the fuel `5 B + 5`, which halts every run the
search can make, at every depth (`indRun_halted`, `checkIndV_noFuel`). More
fuel then changes no run (`inSearch_fuel_eq`) and keeps a proof
(`checkIndV_proved_mono`). For a known step, `B` is read off finitely many
symbolic runs of one layer on a cover of the domain (`natCost_known`,
`treeCost_known`).

The class is `NatStructural c stepV L B`, and `Structural d c stepV L B` over
any domain: the token is not one of the step's symbols, the one-layer cost is
at most `B`, and at fuel `5 B + 5` the spine's level `L` (the frontier after
`L` splits) is a leaf. For every member, at every depth above `L` and every
fuel from `5 B + 5`, the verdict is the one at depth `L + 1`, and it is
neither out of depth nor out of fuel: `Proved`, `Refuted`, or `Open` because a
run is stuck, needs a symbol it may not split, or is rejected at a ground
input. A false claim's search tree need not close (a rejected symbolic answer
is split again, and may be rejected again), but a refutation, once found,
persists at every larger depth and fuel (`checkIndV_refuted_mono`).

The `nat_rec` class. The schematic step, with `z` and `s` as symbols, is a
member at one level (`natRecV_structural`). A member with known `z` and `s` is
searched by running `s` on the neutral `tok n'`, and that run is `s`'s own
business: for `succ ∘ succ` the search proves the claim; for the predecessor,
a triage, it is stuck on the neutral and ends `Open` at every depth from `2`
and fuel from `110`, although the claim holds; for `sOm = λx. ω ω`, which never
finishes and so is a member of every arrow code, it is out of fuel at every
fuel and every depth from `2` (`natRec_member_open`), and no `NatStructural` class contains it. So no fuel
bound holds across the members, and the schematic transfer is the right
statement: one search in which `s (tok n')` is a call, with each member covered
by soundness.

* `Outcome.halted`, `smRun_halted_add`, `smRun_live_add`, `smRun_cycle`, `smRun_reach_cycle`
                                    runs with more fuel: a halted run is unchanged; a run that
                                    comes back to a state it was in never halts
* `inStep`, `inSearch_split`, `inSearch_leaf`, `inSearch_leaf_ne`, `inBody`, `inSearch_body`
                                    one level of the search: a split of the symbol `inStep`
                                    names, or a leaf, whose verdict does not depend on the depth
                                    and is never out of depth
* `Closes`, `Closes.stable`         **depth `n + 1` is enough, and more changes nothing**, for a
                                    search that closes after `n` nested splits
* `inSearch_fuel_eq`, `inSearch_noFuel`, `Closes.fuel_mono`, `inSearch_proved_gref`   once every
                                    run on an invariant's inputs halts, more fuel changes nothing
                                    and no branch is out of fuel; a proof never consults the
                                    ground re-check
* `MemIn`, `StepCost`, `indRun_halted`, `checkIndV_noFuel`, `checkIndV_proved_mono`   **the fuel
                                    bound from the step's one-layer cost**: `5 B + 5`, at every
                                    depth
* `succV`, `spineK`, `spineIn`, `spine_closes`, `natSpine_stable`   **one split per level over
                                    `Nat`**: if the spine's level `L` is a leaf, the search closes
                                    after `L` splits
* `NatStructural`, `NatStructural.terminates`, `NatStructural.proved_mono`   **the class over
                                    `Nat`, and termination for every member**, at depth `L + 1`
                                    and fuel `5 B + 5`, with the same verdict at every larger
                                    depth
* `combine_refuted_of`, `inSearch_refuted_mono`, `indGref_mono`, `checkIndV_refuted_mono`
                                    **a refutation persists** at more depth and fuel, whether or
                                    not the search tree closes
* `frontier`, `closes_of_frontier`, `Structural`, `Structural.terminates`, `Structural.proved_mono`
                                    any domain: a frontier of leaves after `L` splits closes the
                                    search, and the class and its termination
* `doneWithin`, `doneWithin_cost`, `run_cost`, `indCost_of_run`, `layerMk`, `natCost_known`,
  `treeCost_known`                  one-layer costs from symbolic runs on a cover of the domain
* `dbl_structural`, `idR_structural`, `parity_structural`, `structural_examples`, `structural_all`
                                    doubling and the identity by recursion (one level) and
                                    parity (**two levels**) are proved at the computed depth and
                                    fuel and at every larger one; one level less is out of depth;
                                    parity and doubling into `Bool` are refuted at every depth
                                    from `3`, doubling with a search tree split at every level checked
                                    (`dbl_bool_unbounded`)
* `rspStep`, `rsp_structural`, `rsp_examples`, `rsp_bool_unbounded`   over `Tree`: the right
                                    spine's length, one level, proved into `Nat` and refuted into
                                    `Bool`
* `natRecV_structural`, `natRec_search_all`   the schematic `nat_rec` search is a member at one
                                    level, so it proves the claim at every depth from `2` and
                                    fuel from `110`
* `predT_mem`, `natRec_succ2_structural`, `natRec_pred_structural`, `natRec_members`   members
                                    with known `s`: proved for `succ ∘ succ`; `Open`, stuck on
                                    `tok n'`, for the predecessor, though the claim holds
* `sOm`, `sOm_diverges`, `sOm_mem`, `natRec_member_open`, `natRec_member_holds`,
  `natRec_member_not_structural`   **a member of the `nat_rec` class whose search is out of
                                    fuel at every fuel and every depth from `2`**, although its claim holds: the
                                    schematic transfer is the right statement

Not proved here. `L` is found by running the spine; it is not bounded by `B`.
How many `Need` splits a layer of cost `B` can make is not proved (`SymReverse`
leaves it open too), and no bound from `B` alone counts the splits after a
rejection: with a bounded cost the search tree need not close
(`rsp_bool_unbounded`, `dbl_bool_unbounded`; that it never closes is argued, and
shown for the first levels only). `StepCost` is a hypothesis, derived for known steps
from a cover's symbolic runs; there is no procedure that finds `B` for every
step, and the class is defined by runs, not by a syntactic grammar of steps.
Membership imposes no decrease condition on the recursive call: the step that
calls the token on its whole input, `tok inp`, is in `NatStructural .tree (.known idL) 0 2`
(its one run is a leaf). The class certifies the search's behaviour, not that
the recursion is structural.
For the members `nat_rec z s` with known `z` and `s` nothing is proved
uniformly: whether a member is in the class depends on `s`'s symbolic run on an
opaque argument, and is checked member by member. Termination is not a proof: a
member's verdict may be `Open`. With more fuel only proofs and refutations are
shown to be kept: an `Open (rejected v)` at a ground input may become a
refutation, since the ground re-check runs disp's evaluator on the claim's
fuel. The bounds are sufficient, not tight (`natRec_search` proves at fuel
`40`, the class gives `110`). The token-free search (`SymSearch.checkClaim`)
and quotient or arrow domains (no split table) are not treated.
-/
import TreeCalculus.SymInduction
import TreeCalculus.SymReverse

namespace TreeCalculus
namespace Tree
namespace SymM
open Expr

/-! ## Runs with more fuel -/

/-- An outcome more fuel does not change: `Done`, `Need` or `Stuck`. -/
def Outcome.halted : Outcome → Bool
  | .live (.done _) => true
  | .live _ => false
  | _ => true

/-- A finished state stays finished, at any fuel. -/
theorem smRun_done_eq : ∀ (n : Nat) (v : Val), smRun n (.done v) = ⟨.live (.done v), 0, []⟩
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- **A halted run is unchanged by more fuel.** -/
theorem smRun_halted_add : ∀ (a b : Nat) (m : SMachine), (smRun a m).out.halted = true →
    smRun (a + b) m = smRun a m
  | 0, b, m, h => by
    cases m with
    | done v => rw [Nat.zero_add, smRun_done_eq, smRun_done_eq]
    | run f x st => simp [smRun, Outcome.halted] at h
    | ret v st => simp [smRun, Outcome.halted] at h
  | a + 1, b, m, h => by
    by_cases hd : ∃ v, m = .done v
    · obtain ⟨v, rfl⟩ := hd
      rw [smRun_done_eq, smRun_done_eq]
    · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
      rw [show a + 1 + b = (a + b) + 1 by omega]
      rcases e : smStep m with ⟨o, k, cs⟩
      cases o with
      | live m' =>
        rw [smRun_succ_live hm e] at h ⊢
        rw [smRun_succ_live hm e, smRun_halted_add a b m' h]
      | need s m' =>
        rw [smRun_succ_stop hm e (by simp), smRun_succ_stop hm e (by simp)]
      | stuck w m' =>
        rw [smRun_succ_stop hm e (by simp), smRun_succ_stop hm e (by simp)]

/-- A halted run is the same at every larger fuel. -/
theorem smRun_halted_mono {a b : Nat} {m : SMachine} (h : (smRun a m).out.halted = true) (hab : a ≤ b) :
    smRun b m = smRun a m := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  exact smRun_halted_add a c m h

/-- A run that is still live after `a` steps goes on from where it is. -/
theorem smRun_live_add : ∀ (a b : Nat) {m m' : SMachine}, (smRun a m).out = .live m' →
    (smRun (a + b) m).out = (smRun b m').out
  | 0, b, m, m', h => by
    simp only [smRun, Outcome.live.injEq] at h
    subst h
    rw [Nat.zero_add]
  | a + 1, b, m, m', h => by
    by_cases hd : ∃ v, m = .done v
    · obtain ⟨v, rfl⟩ := hd
      rw [smRun_done_eq] at h
      simp only [Outcome.live.injEq] at h
      subst h
      rw [smRun_done_eq, smRun_done_eq]
    · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
      rw [show a + 1 + b = (a + b) + 1 by omega]
      rcases e : smStep m with ⟨o, k, cs⟩
      cases o with
      | live m1 =>
        rw [smRun_succ_live hm e] at h ⊢
        exact smRun_live_add a b h
      | need s m1 => rw [smRun_succ_stop hm e (by simp)] at h; cases h
      | stuck w m1 => rw [smRun_succ_stop hm e (by simp)] at h; cases h

/-- A live state that is not finished has not halted. -/
theorem halted_live {m : SMachine} (hm : ∀ v, m ≠ .done v) : (Outcome.live m).halted = false := by
  cases m with
  | done v => exact absurd rfl (hm v)
  | run _ _ _ => rfl
  | ret _ _ => rfl

/-- **A cycle never halts.** If a run comes back to the state it started from
(not finished) after `p > 0` steps, then no fuel halts it. -/
theorem smRun_cycle {p : Nat} {X : SMachine} (hp : 0 < p) (hX : ∀ v, X ≠ .done v)
    (h : (smRun p X).out = .live X) : ∀ n, (smRun n X).out.halted = false := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : p ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
      rw [smRun_live_add p r h]
      exact ih r (by omega)
    · cases e : (smRun n X).out.halted
      · rfl
      · have h2 : (smRun n X).out = .live X := by
          rw [← smRun_halted_mono e (Nat.le_of_lt (Nat.lt_of_not_le hn))]; exact h
        rw [h2, halted_live hX] at e
        cases e

/-- A run that reaches a cycle never halts. -/
theorem smRun_reach_cycle {a p : Nat} {m X : SMachine} (hp : 0 < p) (hX : ∀ v, X ≠ .done v)
    (ha : (smRun a m).out = .live X) (h : (smRun p X).out = .live X) :
    ∀ n, (smRun n m).out.halted = false := by
  intro n
  by_cases hn : a ≤ n
  · obtain ⟨r, rfl⟩ : ∃ r, n = a + r := ⟨n - a, by omega⟩
    rw [smRun_live_add a r ha]
    exact smRun_cycle hp hX h r
  · cases e : (smRun n m).out.halted
    · rfl
    · have := smRun_halted_mono e (Nat.le_of_lt (Nat.lt_of_not_le hn))
      rw [this] at ha
      rw [ha, halted_live hX] at e
      cases e

/-! ## The search, one level at a time -/

/-- What the search by input does at an input, before recursing: the symbol it
splits, or `none` when the input is a leaf of the search tree (the verdict is
read off the run). -/
def inStep (mk : Val → SMachine) (ok : Val → Val → Bool) (fuel : Nat) (inp : Val) : Option SymId :=
  match smRun fuel (mk inp) with
  | ⟨.live (.done v), _, _⟩ =>
    if ok inp v then none
    else
      match inp with
      | .known _ => none
      | _ => firstSplit inp
  | ⟨.need s _, _, _⟩ => if s ∈ inp.syms then some s else none
  | _ => none

section Search
variable {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool} {dom : Code} {fuel : Nat}

/-- A split: one level of the search is a split of the symbol `inStep` names. -/
theorem inSearch_split {inp : Val} {s : SymId} (h : inStep mk ok fuel inp = some s) (d : Nat) :
    inSearch mk ok gref dom fuel (d + 1) inp =
      splitOn (inSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp := by
  unfold inStep at h
  simp only [inSearch]
  rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
  rw [e] at h
  cases o with
  | live m =>
    cases m with
    | done v =>
      by_cases hv : ok inp v = true
      · simp [hv] at h
      · simp only [hv] at h ⊢
        cases inp with
        | known t => cases h
        | _ => simp only [Bool.false_eq_true, ite_false] at h ⊢; rw [h]
    | run _ _ _ => cases h
    | ret _ _ => cases h
  | need s' m =>
    simp only at h ⊢
    split at h
    · rename_i hs; simp only [Option.some.injEq] at h; subst h; simp [hs]
    · cases h
  | stuck w m => cases h

/-- A leaf: the verdict does not depend on the depth. -/
theorem inSearch_leaf {inp : Val} (h : inStep mk ok fuel inp = none) (d : Nat) :
    inSearch mk ok gref dom fuel (d + 1) inp = inSearch mk ok gref dom fuel 1 inp := by
  unfold inStep at h
  simp only [inSearch]
  rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
  rw [e] at h
  cases o with
  | live m =>
    cases m with
    | done v =>
      by_cases hv : ok inp v = true
      · simp [hv]
      · simp only [hv] at h ⊢
        cases inp with
        | known t => rfl
        | _ => simp only [Bool.false_eq_true, ite_false] at h ⊢; rw [h]
    | run _ _ _ => rfl
    | ret _ _ => rfl
  | need s m =>
    simp only at h ⊢
    split at h
    · cases h
    · rename_i hs; simp [hs]
  | stuck w m => rfl

/-- A leaf's verdict is never "out of depth": `Stuck` is opaque (`smRun_stuck`). -/
theorem inSearch_leaf_ne {inp : Val} (h : inStep mk ok fuel inp = none) :
    inSearch mk ok gref dom fuel 1 inp ≠ .open_ .depth := by
  unfold inStep at h
  have hst := smRun_stuck fuel (mk inp)
  simp only [inSearch]
  rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
  rw [e] at h hst
  cases o with
  | live m =>
    cases m with
    | done v =>
      by_cases hv : ok inp v = true
      · simp [hv]
      · simp only [hv] at h ⊢
        cases inp with
        | known t => simp only [Bool.false_eq_true, ite_false]; split <;> simp
        | _ => simp only [Bool.false_eq_true, ite_false] at h ⊢; rw [h]; simp
    | run _ _ _ => simp
    | ret _ _ => simp
  | need s m =>
    simp only at h ⊢
    split at h
    · cases h
    · rename_i hs; simp [hs]
  | stuck w m =>
    obtain ⟨u, rfl, -⟩ := hst
    simp

end Search

/-! ## Depth: a search that closes after `n` nested splits -/

/-- `combine` is `Open w` only if some branch is. -/
theorem combine_ne : ∀ {vs : List Verdict} {w : Why}, (∀ v ∈ vs, v ≠ .open_ w) → combine vs ≠ .open_ w
  | [], _, _ => by simp [combine]
  | v :: vs, w, h => by
    have hv := h v (List.mem_cons_self ..)
    have hc : combine vs ≠ .open_ w := combine_ne fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases v <;> cases e : combine vs <;> simp only [combine, e, ne_eq, reduceCtorEq, not_false_eq_true] <;>
      simp_all

/-- A split depends on the recursion only at its alternatives. -/
theorem splitOn_congr {r1 r2 : Val → Verdict} {k : Nat} {s : SymId} {inp : Val}
    (h : ∀ alts, s.1.table k = some alts → ∀ alt ∈ alts, r1 (substV s alt inp) = r2 (substV s alt inp)) :
    splitOn r1 k s inp = splitOn r2 k s inp := by
  unfold splitOn
  split
  · next alts ht => rw [List.map_congr_left (h alts ht)]
  · rfl

/-- A split is `Open w`, for `w` not opaque, only if some alternative is. -/
theorem splitOn_ne {r : Val → Verdict} {k : Nat} {s : SymId} {inp : Val} {w : Why} (hw : ∀ u, w ≠ .opaque u)
    (h : ∀ alts, s.1.table k = some alts → ∀ alt ∈ alts, r (substV s alt inp) ≠ .open_ w) :
    splitOn r k s inp ≠ .open_ w := by
  unfold splitOn
  split
  · next alts ht =>
    exact combine_ne fun v hv => by
      obtain ⟨alt, ha, rfl⟩ := List.mem_map.1 hv
      exact h alts ht alt ha
  · intro e; simp only [Verdict.open_.injEq] at e; exact hw _ e.symm

/-- **The search closes after `n` nested splits** (at the given fuel): `inp`
is a leaf of the search tree, or `inStep` splits a symbol and every
alternative closes after `n - 1`. -/
inductive Closes (mk : Val → SMachine) (ok : Val → Val → Bool) (fuel : Nat) : Nat → Val → Prop
  | leaf {n : Nat} {inp : Val} : inStep mk ok fuel inp = none → Closes mk ok fuel n inp
  | split {n : Nat} {inp : Val} {s : SymId} : inStep mk ok fuel inp = some s →
      (∀ alts, s.1.table (freshK (mk inp)) = some alts → ∀ alt ∈ alts,
        Closes mk ok fuel n (substV s alt inp)) →
      Closes mk ok fuel (n + 1) inp

/-- **Depth `n + 1` is enough, and more changes nothing.** If the search
closes after `n` nested splits, then at every depth above `n` its verdict is
the verdict at depth `n + 1`, and it is never "out of depth". -/
theorem Closes.stable {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool} {dom : Code}
    {fuel : Nat} {n : Nat} {inp : Val} (h : Closes mk ok fuel n inp) :
    ∀ d, n < d → inSearch mk ok gref dom fuel d inp = inSearch mk ok gref dom fuel (n + 1) inp ∧
      inSearch mk ok gref dom fuel d inp ≠ .open_ .depth := by
  induction h with
  | @leaf n inp hs =>
    intro d hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [inSearch_leaf hs d', inSearch_leaf hs n]
    exact ⟨rfl, inSearch_leaf_ne hs⟩
  | @split n inp s hs _ ih =>
    intro d hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [inSearch_split hs, inSearch_split hs]
    refine ⟨splitOn_congr fun alts ht alt ha => (ih alts ht alt ha d' (by omega)).1, ?_⟩
    exact splitOn_ne (fun _ => by simp) fun alts ht alt ha => (ih alts ht alt ha d' (by omega)).2

/-! ## Fuel: the search at more fuel -/

/-- The body of the search by input at one level, for a given run and
recursion (`inSearch` unfolds to it, `inSearch_body`). -/
def inBody (ok : Val → Val → Bool) (gref : Tree → Bool) (dom : Code) (rec : Val → Verdict)
    (r : SRun) (k : Nat) (inp : Val) : Verdict :=
  match r with
  | ⟨.live (.done v), _, calls⟩ =>
    if ok inp v then .proved calls.isEmpty
    else
      match inp with
      | .known t => if gref t && dom.memB t then .refuted t else .open_ (.rejected v)
      | _ =>
        match firstSplit inp with
        | some s => splitOn rec k s inp
        | none => .open_ (.rejected v)
  | ⟨.need s _, _, _⟩ =>
    if s ∈ inp.syms then splitOn rec k s inp
    else .open_ (.opaque (.sym s.1 s.2))
  | ⟨.stuck w _, _, _⟩ => .open_ w
  | ⟨.live _, _, _⟩ => .open_ .fuel

/-- The search at depth `d + 1` is its body at the run of the start state. -/
theorem inSearch_body (mk : Val → SMachine) (ok : Val → Val → Bool) (gref : Tree → Bool) (dom : Code)
    (fuel d : Nat) (inp : Val) :
    inSearch mk ok gref dom fuel (d + 1) inp =
      inBody ok gref dom (inSearch mk ok gref dom fuel d) (smRun fuel (mk inp)) (freshK (mk inp)) inp := by
  rfl

/-- The body depends on the recursion only at the split alternatives. -/
theorem inBody_congr {ok : Val → Val → Bool} {gref : Tree → Bool} {dom : Code} {r1 r2 : Val → Verdict}
    (r : SRun) (k : Nat) (inp : Val)
    (h : ∀ s alts, s.1.table k = some alts → ∀ alt ∈ alts, r1 (substV s alt inp) = r2 (substV s alt inp)) :
    inBody ok gref dom r1 r k inp = inBody ok gref dom r2 r k inp := by
  unfold inBody
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · exact splitOn_congr (h _)
        · rfl
  · split
    · exact splitOn_congr (h _)
    · rfl
  · rfl
  · rfl

section FuelSection
variable {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool} {dom : Code} {fuel : Nat}
  {G : Val → Prop}

/-- **More fuel changes nothing** once every run the search can make, on the
inputs of an invariant `G` that splits keep, halts. -/
theorem inSearch_fuel_eq
    (hkeep : ∀ s k alts alt inp, G inp → s.1.table k = some alts → alt ∈ alts → G (substV s alt inp))
    (hrun : ∀ inp, G inp → (smRun fuel (mk inp)).out.halted = true) {fuel' : Nat} (hf : fuel ≤ fuel') :
    ∀ d inp, G inp → inSearch mk ok gref dom fuel' d inp = inSearch mk ok gref dom fuel d inp
  | 0, _, _ => rfl
  | d + 1, inp, hG => by
    rw [inSearch_body, inSearch_body, smRun_halted_mono (hrun inp hG) hf]
    exact inBody_congr _ _ _ fun s alts ht alt ha =>
      inSearch_fuel_eq hkeep hrun hf d _ (hkeep s _ alts alt inp hG ht ha)

/-- **No branch runs out of fuel** once every run on the invariant's inputs
halts. -/
theorem inSearch_noFuel
    (hkeep : ∀ s k alts alt inp, G inp → s.1.table k = some alts → alt ∈ alts → G (substV s alt inp))
    (hrun : ∀ inp, G inp → (smRun fuel (mk inp)).out.halted = true) :
    ∀ d inp, G inp → inSearch mk ok gref dom fuel d inp ≠ .open_ .fuel
  | 0, _, _ => by simp [inSearch]
  | d + 1, inp, hG => by
    have hrec : ∀ s alts, s.1.table (freshK (mk inp)) = some alts → ∀ alt ∈ alts,
        inSearch mk ok gref dom fuel d (substV s alt inp) ≠ .open_ .fuel :=
      fun s alts ht alt ha => inSearch_noFuel hkeep hrun d _ (hkeep s _ alts alt inp hG ht ha)
    have hh := hrun inp hG
    have hst := smRun_stuck fuel (mk inp)
    rw [inSearch_body]
    unfold inBody
    rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
    rw [e] at hh hst
    cases o with
    | live m =>
      cases m with
      | done v =>
        simp only
        split
        · simp
        · split
          · split <;> simp
          · split
            · exact splitOn_ne (fun _ => by simp) (hrec _)
            · simp
      | run _ _ _ => simp [Outcome.halted] at hh
      | ret _ _ => simp [Outcome.halted] at hh
    | need s m =>
      simp only
      split
      · exact splitOn_ne (fun _ => by simp) (hrec _)
      · simp
    | stuck w m =>
      obtain ⟨u, rfl, -⟩ := hst
      simp

/-- At more fuel, a halted run makes the same decision. -/
theorem inStep_fuel_eq {inp : Val} (hrun : (smRun fuel (mk inp)).out.halted = true) {fuel' : Nat}
    (hf : fuel ≤ fuel') : inStep mk ok fuel' inp = inStep mk ok fuel inp := by
  unfold inStep
  rw [smRun_halted_mono hrun hf]

/-- Closing is kept at more fuel, on the invariant's inputs. -/
theorem Closes.fuel_mono
    (hkeep : ∀ s k alts alt inp, G inp → s.1.table k = some alts → alt ∈ alts → G (substV s alt inp))
    (hrun : ∀ inp, G inp → (smRun fuel (mk inp)).out.halted = true) {fuel' : Nat} (hf : fuel ≤ fuel')
    {n : Nat} {inp : Val} (h : Closes mk ok fuel n inp) (hG : G inp) : Closes mk ok fuel' n inp := by
  induction h with
  | leaf hs => exact .leaf (by rw [inStep_fuel_eq (hrun _ hG) hf]; exact hs)
  | @split n inp s hs _ ih =>
    exact .split (by rw [inStep_fuel_eq (hrun _ hG) hf]; exact hs)
      fun alts ht alt ha => ih alts ht alt ha (hkeep s _ alts alt inp hG ht ha)

end FuelSection

/-- **A proof does not consult the ground re-check**: the same search with
any other re-check and membership test proves the claim too. -/
theorem inSearch_proved_gref {mk : Val → SMachine} {ok : Val → Val → Bool} {gref gref' : Tree → Bool}
    {dom dom' : Code} {fuel : Nat} :
    ∀ d inp b, inSearch mk ok gref dom fuel d inp = .proved b →
      inSearch mk ok gref' dom' fuel d inp = .proved b
  | 0, _, _, h => by simp [inSearch] at h
  | d + 1, inp, b, h => by
    rw [inSearch_body] at h ⊢
    have hsplit : ∀ s, splitOn (inSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp = .proved b →
        splitOn (inSearch mk ok gref' dom' fuel d) (freshK (mk inp)) s inp = .proved b := by
      intro s hs
      unfold splitOn at hs ⊢
      split at hs
      · next alts ht =>
        rw [← hs]
        congr 1
        refine List.map_congr_left fun alt ha => ?_
        obtain ⟨b', e, _⟩ := combine_proved hs _ (List.mem_map_of_mem ha)
        rw [e]
        exact inSearch_proved_gref d _ b' e
      · cases hs
    unfold inBody at h ⊢
    rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
    rw [e] at h
    cases o with
    | live m =>
      cases m with
      | done v =>
        simp only at h ⊢
        split
        · rename_i hv; simpa [hv] using h
        · rename_i hv
          simp only [hv, Bool.false_eq_true, ite_false] at h
          cases inp with
          | known t => simp only at h; split at h <;> cases h
          | _ =>
            simp only at h ⊢
            split
            · rename_i s hs; rw [hs] at h; exact hsplit s h
            · rename_i hs; rw [hs] at h; cases h
      | run _ _ _ => cases h
      | ret _ _ => cases h
    | need s m =>
      simp only at h ⊢
      split
      · rename_i hs; simp only [hs, ite_true] at h; exact hsplit s h
      · rename_i hs; simp [hs] at h
    | stuck w m => cases h

/-! ## The induction claim: fuel from the step's own cost -/

/-- The inputs of the induction search: every typed instance is a member of
the domain. The root symbol is one, and splits keep it. -/
def MemIn (d : Code) (inp : Val) : Prop := ∀ σ, Typed σ → d.Mem (inst σ dispAns inp)

/-- The root symbol is an input of the search. -/
theorem memIn_root (d : Code) : MemIn d (.sym d 0) := fun _ hσ => hσ d 0

/-- A split keeps the inputs of the search members (`table_sound`). -/
theorem memIn_subst {d : Code} : ∀ (s : SymId) (k : Nat) (alts : List Val) (alt inp : Val), MemIn d inp →
    s.1.table k = some alts → alt ∈ alts → MemIn d (substV s alt inp) := by
  intro s k alts alt inp h ht ha σ hσ
  rw [inst_subst]
  exact h _ (typed_upd hσ (table_sound ht ha hσ))

/-- The start state of an induction claim has weight `4`. -/
theorem indMk_weight (stepV : Val) (d : Code) (inp : Val) : (indMk stepV d inp).weight = 4 := rfl

/-- The instance of the start state: the step on the token's filling and the input. -/
theorem instM_indMk (σ : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat) (stepV : Val) (d : Code)
    (inp : Val) :
    instM σ φ (indMk stepV d inp) = .run (inst σ φ stepV) (σ (.arr d .tree) 0) [.to (inst σ φ inp)] := rfl

/-- **The step's one-layer cost.** For some typed filling of the step's own
symbols and some tree `tf` standing for the recursion, the step applied to
`tf` and to any member of the domain finishes within `B` concrete steps. The
recursion is cut off: `tf` is any tree (a constant function `△ △ t` answers
each recursive call in one step), so `B` is the cost of one layer, not of the
recursion. -/
def StepCost (d : Code) (stepV : Val) (B : Nat) : Prop :=
  ∃ (σ0 : Code → Nat → Tree) (tf : Tree), Typed σ0 ∧
    ∀ n, d.Mem n → ∃ R, mSettle (mAdvance (.run (inst σ0 dispAns stepV) tf [.to n]) B) = .done R

/-- **Every run of the induction search halts at fuel above `5 B + 4`**, on
every input the search can reach: an instance with the token filled by `tf`
finishes within `B` steps, and `smRun_fuel` turns that into fuel. -/
theorem indRun_halted {d : Code} {stepV : Val} (htk : tokS d ∉ stepV.syms) {B : Nat}
    (hB : StepCost d stepV B) {fuel : Nat} (hf : 5 * B + 4 < fuel) {inp : Val} (hinp : MemIn d inp) :
    (smRun fuel (indMk stepV d inp)).out.halted = true := by
  obtain ⟨σ0, tf, hσ0, hc⟩ := hB
  have hσ : Typed (upd σ0 (tokS d) tf) := typed_upd hσ0 (fun _ _ _ _ _ => trivial)
  have hstep : inst (upd σ0 (tokS d) tf) dispAns stepV = inst σ0 dispAns stepV :=
    inst_congr stepV fun s' hs' => upd_other (fun e => htk (by rw [← e]; exact hs'))
  obtain ⟨R, hR⟩ := hc _ (hinp _ hσ)
  have hN : mSettle (mAdvance (instM (upd σ0 (tokS d) tf) dispAns (indMk stepV d inp)) B) = .done R := by
    rw [instM_indMk, hstep, show upd σ0 (tokS d) tf (.arr d .tree) 0 = tf from upd_same _ _ _]
    exact hR
  obtain ⟨-, -, hl⟩ := smRun_fuel (n := fuel) (m := indMk stepV d inp) dispAns_truthful hN
    (by rw [indMk_weight]; omega)
  rcases e : (smRun fuel (indMk stepV d inp)).out with m' | ⟨s, m'⟩ | ⟨w, m'⟩
  · obtain ⟨v, rfl⟩ := hl m' e; rfl
  · rfl
  · rfl

/-- **The fuel bound.** With fuel above `5 B + 4`, `B` the step's one-layer
cost, no branch of the induction search runs out of fuel, at any depth. -/
theorem checkIndV_noFuel {d c : Code} {stepV : Val} {F : Tree} (htk : tokS d ∉ stepV.syms) {B : Nat}
    (hB : StepCost d stepV B) {fuel : Nat} (hf : 5 * B + 4 < fuel) (depth : Nat) :
    checkIndV d c stepV F fuel depth ≠ .open_ .fuel :=
  inSearch_noFuel (G := MemIn d) memIn_subst (fun _ h => indRun_halted htk hB hf h) depth _ (memIn_root d)

/-- With that fuel, more fuel changes no run of the search; the verdict
changes only through the ground re-check, whose fuel is the claim's
(`indGref`), and a proof is kept. -/
theorem checkIndV_proved_mono {d c : Code} {stepV : Val} {F : Tree} (htk : tokS d ∉ stepV.syms) {B : Nat}
    (hB : StepCost d stepV B) {fuel depth : Nat} (hf : 5 * B + 4 < fuel) {b : Bool}
    (h : checkIndV d c stepV F fuel depth = .proved b) {fuel' : Nat} (hf' : fuel ≤ fuel') :
    checkIndV d c stepV F fuel' depth = .proved b := by
  unfold checkIndV at h ⊢
  rw [inSearch_fuel_eq (G := MemIn d) memIn_subst (fun _ h => indRun_halted htk hB hf h) hf' depth _
    (memIn_root d)]
  exact inSearch_proved_gref depth _ b h

/-- A symbolic run to `Done` bounds the concrete count of every instance whose
calls are all of constant functions `△ △ t`: each is answered in one step and
charged at most one. -/
theorem run_cost {m : SMachine} {n k : Nat} {v : Val} {cs : List SCall}
    (h : smRun n m = ⟨.live (.done v), k, cs⟩) {σ : Code → Nat → Tree}
    (hK : ∀ c ∈ cs, ∃ t, inst σ dispAns c.fn = .fork .leaf t) {B : Nat} (hB : k + cs.length ≤ B) :
    mSettle (mAdvance (instM σ dispAns m) B) = .done (inst σ dispAns v) := by
  have hE : ∀ c ∈ cs, ∃ t, EvalDisp (c.F σ dispAns) (c.X σ dispAns) t 1 := by
    intro c hc
    obtain ⟨t, ht⟩ := hK c hc
    exact ⟨t, by unfold SCall.F; rw [ht]; exact .k _ _⟩
  have hA : Answers σ dispAns cs := by
    intro c hc
    obtain ⟨t, ht⟩ := hE c hc
    rw [dispAns_truthful _ _ _ _ ht]; exact ht
  have hch : charges σ dispAns cs ≤ cs.length := by
    have h1 : ∀ c ∈ cs, charge σ dispAns c ≤ 1 := by
      intro c hc
      obtain ⟨t, ht⟩ := hE c hc
      unfold charge
      rw [dispAns_truthful _ _ _ _ ht]
      split
      · simp only [kc]; split <;> omega
      · exact Nat.le_refl _
    unfold charges
    clear h hE hA hB hK
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := h1 c (List.mem_cons_self ..)
      have := ih fun c' hc' => h1 c' (List.mem_cons_of_mem _ hc')
      omega
  exact ((smRun_done_iff h hA).1 B _).2 ⟨by omega, rfl⟩

/-- `run_cost` for the induction claim's start: the step on the token filled
by `△ △ t0` and the input's instance finishes within `B`. -/
theorem indCost_of_run {stepV : Val} {d : Code} {inp : Val} {n k : Nat} {v : Val} {cs : List SCall}
    (h : smRun n (indMk stepV d inp) = ⟨.live (.done v), k, cs⟩) {σ : Code → Nat → Tree} {t0 : Tree}
    (htok : σ (.arr d .tree) 0 = .fork .leaf t0) (hK : ∀ c ∈ cs, ∃ t, inst σ dispAns c.fn = .fork .leaf t)
    {B : Nat} (hB : k + cs.length ≤ B) :
    ∃ R, mSettle (mAdvance (.run (inst σ dispAns stepV) (.fork .leaf t0) [.to (inst σ dispAns inp)]) B) =
      .done R := by
  have := run_cost h hK hB
  rw [instM_indMk, htok] at this
  exact ⟨_, this⟩

/-! ## Depth over `Nat`: the spine -/

/-- `succ^j v`, as half-known values. -/
def succV : Nat → Val → Val
  | 0, v => v
  | j + 1, v => .hfork (.known .leaf) (succV j v)

/-- The natural `j`. -/
def natT : Nat → Tree
  | 0 => .leaf
  | j + 1 => .fork .leaf (natT j)

/-- `succ^j v` has the symbols of `v`. -/
theorem syms_succV (v : Val) : ∀ j, (succV j v).syms = v.syms
  | 0 => rfl
  | j + 1 => by simp [succV, Val.syms, syms_succV v j]

/-- The zero branch of a spine level is the ground natural `j`. -/
theorem substV_succV_zero (k : Nat) :
    ∀ j, substV (.nat, k) (.known .leaf) (succV j (.sym .nat k)) = .known (natT j)
  | 0 => by simp [succV, substV, natT]
  | j + 1 => by simp [succV, substV, natT, substV_succV_zero k j, mkFork]

/-- The successor branch of a spine level is the next level. -/
theorem substV_succV_succ (k k' : Nat) :
    ∀ j, substV (.nat, k) (.hfork (.known .leaf) (.sym .nat k')) (succV j (.sym .nat k)) =
      succV (j + 1) (.sym .nat k')
  | 0 => by simp [succV, substV]
  | j + 1 => by
    rw [succV, substV, substV_succV_succ k k' j]
    simp [substV, succV, mkFork]

section Spine
variable {mk : Val → SMachine} {ok : Val → Val → Bool} {fuel : Nat}

/-- A ground input is a leaf of the search: it has no symbol to split. -/
theorem inStep_known (t : Tree) : inStep mk ok fuel (.known t) = none := by
  unfold inStep
  rcases smRun fuel (mk (.known t)) with ⟨o, k, cs⟩
  cases o with
  | live m =>
    cases m with
    | done v => simp only; split <;> rfl
    | run _ _ _ => rfl
    | ret _ _ => rfl
  | need s m => simp [Val.syms]
  | stuck w m => rfl

/-- The search splits only a symbol of the input. -/
theorem inStep_syms {inp : Val} {s : SymId} (h : inStep mk ok fuel inp = some s) : s ∈ inp.syms := by
  unfold inStep at h
  rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
  rw [e] at h
  cases o with
  | live m =>
    cases m with
    | done v =>
      by_cases hv : ok inp v = true
      · simp [hv] at h
      · simp only [hv, Bool.false_eq_true, ite_false] at h
        cases inp with
        | known t => cases h
        | _ => exact (firstSplit_spec h).1
    | run _ _ _ => cases h
    | ret _ _ => cases h
  | need s' m =>
    simp only at h
    split at h
    · rename_i hs; simp only [Option.some.injEq] at h; subst h; exact hs
    · cases h
  | stuck w m => cases h

end Spine

/-- The names of the spine's symbols: level `0` has `k`, and each split names
its successor's symbol fresh above the run's start state. -/
def spineK (mk : Val → SMachine) (k : Nat) : Nat → Nat
  | 0 => k
  | j + 1 => freshK (mk (succV j (.sym .nat (spineK mk k j))))

/-- **The spine**: the input at level `j` of the `Nat` search, `succ^j n` with
`n` the level's symbol. The search tree over `Nat` is this spine, with the
ground natural `j` hanging off level `j`. -/
def spineIn (mk : Val → SMachine) (k j : Nat) : Val := succV j (.sym .nat (spineK mk k j))

/-- **One split per level.** If the spine's run at level `L` is a leaf of the
search (it neither needs the level's symbol nor is rejected), the search from
level `j ≤ L` closes after `L - j` nested splits: each level splits only its
own symbol, its zero branch is ground, and its successor branch is the next
level. -/
theorem spine_closes {mk : Val → SMachine} {ok : Val → Val → Bool} {fuel k L : Nat}
    (hL : inStep mk ok fuel (spineIn mk k L) = none) : ∀ i j, j + i = L → Closes mk ok fuel i (spineIn mk k j)
  | 0, j, h => by
    obtain rfl : j = L := by omega
    exact .leaf hL
  | i + 1, j, h => by
    rcases e : inStep mk ok fuel (spineIn mk k j) with _ | s
    · exact .leaf e
    · have hs := inStep_syms e
      simp only [spineIn, syms_succV, Val.syms, List.mem_singleton] at hs
      subst hs
      refine .split e fun alts ht alt ha => ?_
      simp only [Code.table, Option.some.injEq] at ht
      subst ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · rw [spineIn, substV_succV_zero]; exact .leaf (inStep_known _)
      · rw [spineIn, substV_succV_succ]
        exact spine_closes hL i (j + 1) (by omega)

/-- **The depth bound over `Nat`.** If the spine's run at level `L` is a leaf,
then at every depth above `L` the search from the root symbol has the verdict
it has at depth `L + 1`, and that verdict is not "out of depth". -/
theorem natSpine_stable {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool} {fuel L : Nat}
    (hL : inStep mk ok fuel (spineIn mk 0 L) = none) :
    ∀ D, L < D → inSearch mk ok gref .nat fuel D (.sym .nat 0) = inSearch mk ok gref .nat fuel (L + 1) (.sym .nat 0) ∧
      inSearch mk ok gref .nat fuel D (.sym .nat 0) ≠ .open_ .depth :=
  (spine_closes hL L 0 (by omega)).stable

/-! ## The class: structurally recursive steps over `Nat` -/

/-- The check of the induction claim at codomain `c`. -/
def indOk (d c : Code) : Val → Val → Bool := fun inp v => memT d c inp c v

/-- **A structurally recursive step over `Nat`, inspecting `L` levels, of
one-layer cost `B`.** The token is not one of the step's symbols; the step's
one-layer cost is at most `B` (`StepCost`); and at fuel `5 B + 5` the spine's
run at level `L`, on `succ^L n`, is a leaf of the search: it neither needs the
level's symbol nor is rejected. `L` is found by running the step on the spine,
level by level, without searching; `B` by bounding one layer. Despite the
name, nothing requires the recursive call to be on a smaller input. -/
structure NatStructural (c : Code) (stepV : Val) (L B : Nat) : Prop where
  tok : tokS .nat ∉ stepV.syms
  cost : StepCost .nat stepV B
  levels : inStep (indMk stepV .nat) (indOk .nat c) (5 * B + 5) (spineIn (indMk stepV .nat) 0 L) = none

/-- **The induction search terminates on every member of the class**, with
depth and fuel computed from the step: at every depth above `L` and every fuel
from `5 B + 5`, the verdict is the verdict at depth `L + 1`, and it is neither
"out of depth" nor "out of fuel": `Proved`, `Refuted`, or `Open` because a run
is stuck, needs a symbol it may not split, or is rejected. -/
theorem NatStructural.terminates {c : Code} {stepV : Val} {L B : Nat} (h : NatStructural c stepV L B)
    (F : Tree) {fuel D : Nat} (hf : 5 * B + 5 ≤ fuel) (hD : L < D) :
    checkIndV .nat c stepV F fuel D = checkIndV .nat c stepV F fuel (L + 1) ∧
      checkIndV .nat c stepV F fuel D ≠ .open_ .depth ∧ checkIndV .nat c stepV F fuel D ≠ .open_ .fuel := by
  have hrun : ∀ inp, MemIn .nat inp → (smRun (5 * B + 5) (indMk stepV .nat inp)).out.halted = true :=
    fun _ hi => indRun_halted h.tok h.cost (by omega) hi
  have hcl := (spine_closes h.levels L 0 (by omega)).fuel_mono memIn_subst hrun hf (memIn_root .nat)
  obtain ⟨h1, h2⟩ := hcl.stable (gref := indGref F c fuel) (dom := .nat) D hD
  exact ⟨h1, h2, checkIndV_noFuel h.tok h.cost (by omega) D⟩

/-- **A proof at the computed depth and fuel is a proof at every larger one.** -/
theorem NatStructural.proved_mono {c : Code} {stepV : Val} {L B : Nat} (h : NatStructural c stepV L B)
    {F : Tree} {b : Bool} (hp : checkIndV .nat c stepV F (5 * B + 5) (L + 1) = .proved b) {fuel D : Nat}
    (hf : 5 * B + 5 ≤ fuel) (hD : L < D) : checkIndV .nat c stepV F fuel D = .proved b := by
  rw [(h.terminates F hf hD).1]
  exact checkIndV_proved_mono h.tok h.cost (by omega) hp hf

/-! ## Refutations persist

A refuted claim's search tree need not close: a symbolic input whose answer
is rejected is split again, and its successor may be rejected again. The verdict is
still settled, because `combine` returns a refutation whatever the other
branches give, and a refutation persists at more depth and fuel (its witness
may change: the first refuted branch is reported). -/

/-- A refuted branch makes `combine` refuted (perhaps by an earlier branch). -/
theorem combine_refuted_of : ∀ {vs : List Verdict}, (∃ t, Verdict.refuted t ∈ vs) →
    ∃ t', combine vs = .refuted t'
  | [], ⟨_, h⟩ => absurd h List.not_mem_nil
  | v :: vs, ⟨t, h⟩ => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨t, by simp [combine]⟩
    · obtain ⟨t', e⟩ := combine_refuted_of ⟨t, h⟩
      cases v <;> simp [combine, e]

/-- A refuted split stays refuted under a recursion that keeps refutations. -/
theorem splitOn_refuted_mono {r r' : Val → Verdict} {k : Nat} {s : SymId} {inp : Val} {t : Tree}
    (h : splitOn r k s inp = .refuted t)
    (hr : ∀ alts, s.1.table k = some alts → ∀ alt ∈ alts, ∀ t, r (substV s alt inp) = .refuted t →
      ∃ t', r' (substV s alt inp) = .refuted t') :
    ∃ t', splitOn r' k s inp = .refuted t' := by
  unfold splitOn at h ⊢
  split at h
  · next alts ht =>
    obtain ⟨alt, ha, e⟩ := List.mem_map.1 (combine_refuted h)
    obtain ⟨t', e'⟩ := hr alts ht alt ha t e
    exact combine_refuted_of ⟨t', List.mem_map.2 ⟨alt, ha, e'⟩⟩
  · cases h

/-- **A refutation persists** at more depth, and with a re-check that rejects
at least as much. -/
theorem inSearch_refuted_mono {mk : Val → SMachine} {ok : Val → Val → Bool} {gref gref' : Tree → Bool}
    {dom : Code} {fuel : Nat} (hg : ∀ t, gref t = true → gref' t = true) :
    ∀ d d' inp t, d ≤ d' → inSearch mk ok gref dom fuel d inp = .refuted t →
      ∃ t', inSearch mk ok gref' dom fuel d' inp = .refuted t'
  | 0, _, _, _, _, h => by simp [inSearch] at h
  | d + 1, d', inp, t, hd, h => by
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
    have hrec : ∀ s, splitOn (inSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp = .refuted t →
        ∃ t', splitOn (inSearch mk ok gref' dom fuel d'') (freshK (mk inp)) s inp = .refuted t' :=
      fun s hs => splitOn_refuted_mono hs fun _ _ _ _ t e => inSearch_refuted_mono hg d d'' _ t (by omega) e
    rw [inSearch_body] at h ⊢
    unfold inBody at h ⊢
    rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
    rw [e] at h
    cases o with
    | live m =>
      cases m with
      | done v =>
        simp only at h ⊢
        by_cases hv : ok inp v = true
        · simp [hv] at h
        · simp only [hv, Bool.false_eq_true, ite_false] at h ⊢
          cases inp with
          | known t0 =>
            simp only at h ⊢
            by_cases hc : (gref t0 && dom.memB t0) = true
            · simp only [Bool.and_eq_true] at hc
              exact ⟨t0, by simp [hg t0 hc.1, hc.2]⟩
            · simp [hc] at h
          | _ =>
            simp only at h ⊢
            split
            · rename_i s hs; rw [hs] at h; exact hrec s h
            · rename_i hs; rw [hs] at h; cases h
      | run _ _ _ => cases h
      | ret _ _ => cases h
    | need s m =>
      simp only at h ⊢
      split
      · rename_i hs; simp only [hs, ite_true] at h; exact hrec s h
      · rename_i hs; simp [hs] at h
    | stuck w m => cases h

/-- The ground re-check rejects at least as much at more fuel. -/
theorem indGref_mono {F : Tree} {c : Code} {fuel fuel' : Nat} (hf : fuel ≤ fuel') {t : Tree}
    (h : indGref F c fuel t = true) : indGref F c fuel' t = true := by
  unfold indGref at h ⊢
  rcases e : runDisp fuel F t with _ | p
  · rw [e] at h; cases h
  · rw [e] at h; rw [runDisp_mono_le hf e]; exact h

/-- **A refuted induction claim stays refuted** at every larger depth and
fuel, once the fuel is above `5 B + 4` for its one-layer cost `B`. -/
theorem checkIndV_refuted_mono {d c : Code} {stepV : Val} {F : Tree} (htk : tokS d ∉ stepV.syms) {B : Nat}
    (hB : StepCost d stepV B) {fuel D : Nat} (hf : 5 * B + 4 < fuel) {t : Tree}
    (h : checkIndV d c stepV F fuel D = .refuted t) {fuel' D' : Nat} (hf' : fuel ≤ fuel') (hD : D ≤ D') :
    ∃ t', checkIndV d c stepV F fuel' D' = .refuted t' := by
  unfold checkIndV at h ⊢
  rw [inSearch_fuel_eq (G := MemIn d) memIn_subst (fun _ h => indRun_halted htk hB hf h) hf' D' _
    (memIn_root d)]
  exact inSearch_refuted_mono (fun _ h => indGref_mono hf' h) D D' _ t hD h

/-! ## Any domain: the frontier of the search tree

Over `Tree` a split has three alternatives, two of them with symbols, so the
search tree branches; its frontier after `j` splits is a finite list, and the
class asks that every input on the frontier after `L` splits be a leaf. -/

/-- The inputs the search reaches after exactly `j` nested splits; an input
that is a leaf earlier contributes none. -/
def frontier (mk : Val → SMachine) (ok : Val → Val → Bool) (fuel : Nat) : Nat → Val → List Val
  | 0, inp => [inp]
  | j + 1, inp =>
    match inStep mk ok fuel inp with
    | none => []
    | some s =>
      match s.1.table (freshK (mk inp)) with
      | some alts => alts.flatMap fun alt => frontier mk ok fuel j (substV s alt inp)
      | none => []

/-- **A frontier of leaves closes the search.** -/
theorem closes_of_frontier {mk : Val → SMachine} {ok : Val → Val → Bool} {fuel : Nat} :
    ∀ (L : Nat) (inp : Val), (∀ x ∈ frontier mk ok fuel L inp, inStep mk ok fuel x = none) →
      Closes mk ok fuel L inp
  | 0, inp, h => .leaf (h inp (by simp [frontier]))
  | L + 1, inp, h => by
    rcases e : inStep mk ok fuel inp with _ | s
    · exact .leaf e
    · refine .split e fun alts ht alt ha => closes_of_frontier L _ fun x hx => h x ?_
      simp only [frontier, e, ht, List.mem_flatMap]
      exact ⟨alt, ha, hx⟩

/-- **A structurally recursive step over any domain, with `L` levels and
one-layer cost `B`**: as `NatStructural`, with the spine replaced by the
frontier after `L` splits, all of whose inputs are leaves at fuel `5 B + 5`. -/
structure Structural (d c : Code) (stepV : Val) (L B : Nat) : Prop where
  tok : tokS d ∉ stepV.syms
  cost : StepCost d stepV B
  levels : (frontier (indMk stepV d) (indOk d c) (5 * B + 5) L (.sym d 0)).all
    (fun x => inStep (indMk stepV d) (indOk d c) (5 * B + 5) x == none) = true

/-- **The induction search terminates on every member**, over any domain: at
every depth above `L` and fuel from `5 B + 5` the verdict is the one at depth
`L + 1`, neither out of depth nor out of fuel. -/
theorem Structural.terminates {d c : Code} {stepV : Val} {L B : Nat} (h : Structural d c stepV L B)
    (F : Tree) {fuel D : Nat} (hf : 5 * B + 5 ≤ fuel) (hD : L < D) :
    checkIndV d c stepV F fuel D = checkIndV d c stepV F fuel (L + 1) ∧
      checkIndV d c stepV F fuel D ≠ .open_ .depth ∧ checkIndV d c stepV F fuel D ≠ .open_ .fuel := by
  have hrun : ∀ inp, MemIn d inp → (smRun (5 * B + 5) (indMk stepV d inp)).out.halted = true :=
    fun _ hi => indRun_halted h.tok h.cost (by omega) hi
  have hfr := h.levels
  simp only [List.all_eq_true, beq_iff_eq] at hfr
  have hcl := (closes_of_frontier L _ hfr).fuel_mono memIn_subst hrun hf (memIn_root d)
  obtain ⟨h1, h2⟩ := hcl.stable (gref := indGref F c fuel) (dom := d) D hD
  exact ⟨h1, h2, checkIndV_noFuel h.tok h.cost (by omega) D⟩

/-- **A proof at the computed depth and fuel is a proof at every larger one.** -/
theorem Structural.proved_mono {d c : Code} {stepV : Val} {L B : Nat} (h : Structural d c stepV L B)
    {F : Tree} {b : Bool} (hp : checkIndV d c stepV F (5 * B + 5) (L + 1) = .proved b) {fuel D : Nat}
    (hf : 5 * B + 5 ≤ fuel) (hD : L < D) : checkIndV d c stepV F fuel D = .proved b := by
  rw [(h.terminates F hf hD).1]
  exact checkIndV_proved_mono h.tok h.cost (by omega) hp hf

/-! ## One-layer costs from symbolic runs -/

/-- A symbolic run that reaches `Done` within `B` counted steps plus calls,
calling only functions `fns` accepts. -/
def doneWithin (n B : Nat) (m : SMachine) (fns : Val → Bool) : Bool :=
  match smRun n m with
  | ⟨.live (.done _), k, cs⟩ => decide (k + cs.length ≤ B) && cs.all fun c => fns c.fn
  | _ => false

/-- `doneWithin` bounds every instance whose calls are of constant functions. -/
theorem doneWithin_cost {n B : Nat} {m : SMachine} {fns : Val → Bool} (h : doneWithin n B m fns = true)
    {σ : Code → Nat → Tree} (hK : ∀ f, fns f = true → ∃ t, inst σ dispAns f = .fork .leaf t) :
    ∃ R, mSettle (mAdvance (instM σ dispAns m) B) = .done R := by
  unfold doneWithin at h
  rcases e : smRun n m with ⟨o, k, cs⟩
  rw [e] at h
  cases o with
  | live m' =>
    cases m' with
    | done v =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact ⟨_, run_cost e (fun c hc => hK _ (h.2 c hc)) h.1⟩
    | run _ _ _ => cases h
    | ret _ _ => cases h
  | need _ _ => cases h
  | stuck _ _ => cases h

/-- `succ^j t`, on trees. -/
def iterT : Nat → Tree → Tree
  | 0, t => t
  | j + 1, t => .fork .leaf (iterT j t)

/-- The instance of `succ^j v` is `succ^j` of `v`'s. -/
theorem inst_succV {σ : Code → Nat → Tree} {φ : Tree → Tree → Tree × Nat} (v : Val) :
    ∀ j, inst σ φ (succV j v) = iterT j (inst σ φ v)
  | 0 => rfl
  | j + 1 => by simp [succV, inst, iterT, inst_succV v j]

/-- Every natural is a small one or `succ^j` of a natural. -/
theorem nat_cover : ∀ (j : Nat) {n : Tree}, IsNat n → (∃ i < j, n = natT i) ∨ ∃ n', n = iterT j n'
  | 0, n, _ => .inr ⟨n, rfl⟩
  | j + 1, _, .zero => .inl ⟨0, by omega, rfl⟩
  | j + 1, _, @IsNat.succ n1 h1 =>
    match nat_cover j h1 with
    | .inl ⟨i, hi, e⟩ => .inl ⟨i + 1, by omega, by rw [e]; rfl⟩
    | .inr ⟨n', e⟩ => .inr ⟨n', by rw [e]; rfl⟩

/-- The start of one layer: the step applied to the constant function
`△ △ △` (answering every recursive call `0`) and to the input. -/
def layerMk (stepV inp : Val) : SMachine := .run stepV (.known (.fork .leaf .leaf)) [.to inp]

/-- The instance of one layer's start. -/
theorem instM_layerMk (σ : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat) (stepV inp : Val) :
    instM σ φ (layerMk stepV inp) = .run (inst σ φ stepV) (.fork .leaf .leaf) [.to (inst σ φ inp)] := rfl

/-- **A known step's one-layer cost, from `j + 1` symbolic runs** of one layer
(the recursion answered by a constant): on the naturals below `j` and on
`succ^j n`, each reaching `Done` within `B`. -/
theorem natCost_known (step : Tree) (B j : Nat)
    (hg : ∀ i < j, doneWithin 100 B (layerMk (.known step) (.known (natT i))) (fun _ => false) = true)
    (hs : doneWithin 100 B (layerMk (.known step) (succV j (.sym .nat 1))) (fun _ => false) = true) :
    StepCost .nat (.known step) B := by
  refine ⟨fun c _ => c.dflt, .fork .leaf .leaf, typed_dflt, fun n hn => ?_⟩
  rcases nat_cover j hn with ⟨i, hi, rfl⟩ | ⟨n', rfl⟩
  · exact doneWithin_cost (σ := fun c _ => c.dflt) (hg i hi) (fun _ h => absurd h (by simp))
  · have := doneWithin_cost (σ := upd (fun c _ => c.dflt) (.nat, 1) n') hs (fun _ h => absurd h (by simp))
    rw [instM_layerMk, inst_succV] at this
    simp only [inst] at this
    exact this

/-! ## Examples -/

/-- A known step holds no token. -/
theorem known_tok (t : Tree) : tokS .nat ∉ (Val.known t).syms := by simp [Val.syms]

/-- Doubling inspects one level and costs at most `14` a layer. -/
theorem dbl_structural : NatStructural .nat (.known dblStep) 1 14 :=
  ⟨known_tok _, natCost_known _ 14 1 (by decide) (by decide), by decide⟩

/-- The identity by recursion: one level, at most `11` a layer. -/
theorem idR_structural : NatStructural .nat (.known idRStep) 1 11 :=
  ⟨known_tok _, natCost_known _ 11 1 (by decide) (by decide), by decide⟩

/-- Parity (`p 0 = 0`, `p 1 = 1`, `p (n + 2) = p n`): **two levels**, at most
`14` a layer. Its recursive call is on the piece two levels down. -/
theorem parity_structural : NatStructural .nat (.known parityStep) 2 14 :=
  ⟨known_tok _, natCost_known _ 14 2 (by decide) (by decide), by decide⟩

/-- At codomain `Bool`, parity's spine is the same; it is refuted. -/
theorem parity_bool_structural : NatStructural .bool (.known parityStep) 2 14 :=
  ⟨known_tok _, natCost_known _ 14 2 (by decide) (by decide), by decide⟩

set_option maxRecDepth 100000 in
/-- **The verdicts at the computed depth and fuel, and that the depth is
tight**: doubling and the identity are proved at depth `2` (fuel `75` and
`60`), parity at depth `3` (fuel `75`); one level less is out of depth; parity
and doubling into `Bool` are refuted on `1`. -/
theorem structural_examples :
    checkInd .nat .nat dblStep (fixD dblStep) 75 2 = .proved false ∧
    checkInd .nat .nat dblStep (fixD dblStep) 75 1 = .open_ .depth ∧
    checkInd .nat .nat idRStep (fixD idRStep) 60 2 = .proved false ∧
    checkInd .nat .nat parityStep parityT 75 3 = .proved false ∧
    checkInd .nat .nat parityStep parityT 75 2 = .open_ .depth ∧
    checkInd .nat .bool parityStep parityT 75 3 = .refuted (.fork .leaf .leaf) ∧
    checkInd .nat .bool dblStep (fixD dblStep) 75 3 = .refuted (.fork .leaf .leaf) := by
  decide

/-- **So at every larger depth and fuel**: doubling and the identity by
recursion are proved at every depth from `2`, parity at every depth from `3`,
with fuel from the computed bound. Parity and doubling into `Bool` are refuted
at every depth from `3`: parity's search tree is finite (its level `2` answers
`tok n''`, accepted at `Bool`), doubling's is split at each of the first four
levels (each successor answer `succ (succ (tok n'))` is rejected and split
again, `dbl_bool_unbounded`; that it never closes is argued, not proved), and
the refutation persists all the same. -/
theorem structural_all {fuel D : Nat} :
    (75 ≤ fuel → 2 ≤ D → checkInd .nat .nat dblStep (fixD dblStep) fuel D = .proved false) ∧
    (60 ≤ fuel → 2 ≤ D → checkInd .nat .nat idRStep (fixD idRStep) fuel D = .proved false) ∧
    (75 ≤ fuel → 3 ≤ D → checkInd .nat .nat parityStep parityT fuel D = .proved false) ∧
    (75 ≤ fuel → 3 ≤ D → ∃ t, checkInd .nat .bool parityStep parityT fuel D = .refuted t) ∧
    (75 ≤ fuel → 3 ≤ D → ∃ t, checkInd .nat .bool dblStep (fixD dblStep) fuel D = .refuted t) :=
  ⟨fun hf hD => dbl_structural.proved_mono structural_examples.1 hf hD,
   fun hf hD => idR_structural.proved_mono structural_examples.2.2.1 hf hD,
   fun hf hD => parity_structural.proved_mono structural_examples.2.2.2.1 hf hD,
   fun hf hD => checkIndV_refuted_mono parity_bool_structural.tok parity_bool_structural.cost (by omega)
     structural_examples.2.2.2.2.2.1 hf hD,
   fun hf hD => checkIndV_refuted_mono dbl_structural.tok dbl_structural.cost (by omega)
     structural_examples.2.2.2.2.2.2 hf hD⟩

/-- Doubling into `Bool` does not close at any of the first four spine
levels: each is split. -/
theorem dbl_bool_unbounded :
    (List.range 4).all (fun L => inStep (indMk (.known dblStep) .nat) (indOk .nat .bool) 75
      (spineIn (indMk (.known dblStep) .nat) 0 L) != none) = true := by
  decide

/-! ## A step over `Tree` -/

/-- **A known step's one-layer cost over `Tree`, from three symbolic runs**:
on `△`, `△ u` and `△ u w`. -/
theorem treeCost_known (step : Tree) (B : Nat)
    (h0 : doneWithin 100 B (layerMk (.known step) (.known .leaf)) (fun _ => false) = true)
    (h1 : doneWithin 100 B (layerMk (.known step) (.hstem (.sym .tree 1))) (fun _ => false) = true)
    (h2 : doneWithin 100 B (layerMk (.known step) (.hfork (.sym .tree 1) (.sym .tree 2))) (fun _ => false) = true) :
    StepCost .tree (.known step) B := by
  refine ⟨fun c _ => c.dflt, .fork .leaf .leaf, typed_dflt, fun n _ => ?_⟩
  have hK : ∀ f, (fun _ => false) f = true → ∃ t, inst (φ := dispAns) (σ := fun c _ => c.dflt) f = .fork .leaf t :=
    fun _ h => absurd h (by simp)
  cases n with
  | leaf => exact doneWithin_cost (σ := fun c _ => c.dflt) h0 hK
  | stem u =>
    have := doneWithin_cost (σ := upd (fun c _ => c.dflt) (.tree, 1) u) h1 (fun _ h => absurd h (by simp))
    rw [instM_layerMk] at this
    simp only [inst] at this
    exact this
  | fork u w =>
    have := doneWithin_cost (σ := upd (upd (fun c _ => c.dflt) (.tree, 1) u) (.tree, 2) w) h2
      (fun _ h => absurd h (by simp))
    rw [instM_layerMk] at this
    have e1 : upd (upd (fun c _ => c.dflt) (.tree, 1) u) (.tree, 2) w .tree 1 = u := by simp [upd]
    simp only [inst, e1] at this
    exact this

/-- The right spine's length: `F △ = 0`, `F (△ u) = succ (F u)`,
`F (△ u w) = succ (F w)`, a triage whose stem and fork branches call the
token on a child. -/
def rspStep : Tree :=
  lam ρ0 (bF (bF (.const .leaf) (bF (bS (.const (.fork .leaf (.stem .leaf)))) (.var none)))
    (bF (.const .leaf) (bF (bS (.const (.fork .leaf (.stem .leaf)))) (.var none))))

/-- Over `Tree` into `Nat`: one level, at most `17` a layer. -/
theorem rsp_structural : Structural .tree .nat (.known rspStep) 1 17 :=
  ⟨by simp [Val.syms], treeCost_known _ 17 (by decide) (by decide) (by decide), by decide⟩

set_option maxRecDepth 100000 in
/-- **Over `Tree`**: the right spine's length is proved a natural at depth `2`
and fuel `90` (one level less is out of depth), and so at every larger depth
and fuel. It is not a boolean: refuted on `△ △` at depth `3`, and refuted at
every larger depth and fuel, although its search tree is still split at the
frontiers checked (each successor answer is rejected and split again,
`rsp_bool_unbounded`; that it never closes is argued, not proved). -/
theorem rsp_examples {fuel D : Nat} :
    checkInd .tree .nat rspStep (fixD rspStep) 90 2 = .proved false ∧
    checkInd .tree .nat rspStep (fixD rspStep) 90 1 = .open_ .depth ∧
    checkInd .tree .bool rspStep (fixD rspStep) 90 3 = .refuted (.stem .leaf) ∧
    (90 ≤ fuel → 2 ≤ D → checkInd .tree .nat rspStep (fixD rspStep) fuel D = .proved false) ∧
    (90 ≤ fuel → 3 ≤ D → ∃ t, checkInd .tree .bool rspStep (fixD rspStep) fuel D = .refuted t) := by
  have h1 : checkInd .tree .nat rspStep (fixD rspStep) 90 2 = .proved false := by decide
  have h2 : checkInd .tree .bool rspStep (fixD rspStep) 90 3 = .refuted (.stem .leaf) := by decide
  exact ⟨h1, by decide, h2, fun hf hD => rsp_structural.proved_mono h1 hf hD,
    fun hf hD => checkIndV_refuted_mono rsp_structural.tok rsp_structural.cost (by omega) h2 hf hD⟩

/-- The search for `Bool` has no frontier of leaves at `2` or `3` splits. -/
theorem rsp_bool_unbounded :
    ((frontier (indMk (.known rspStep) .tree) (indOk .tree .bool) 90 2 (.sym .tree 0)).all
      (fun x => inStep (indMk (.known rspStep) .tree) (indOk .tree .bool) 90 x == none)) = false ∧
    ((frontier (indMk (.known rspStep) .tree) (indOk .tree .bool) 90 3 (.sym .tree 0)).all
      (fun x => inStep (indMk (.known rspStep) .tree) (indOk .tree .bool) 90 x == none)) = false := by
  decide

/-! ## The schematic `nat_rec` search is a member -/

/-- The schematic step's symbols are `z` and `s`. -/
theorem natRecV_syms {c : Code} {s' : SymId} (h : s' ∈ (natRecV c).syms) :
    s' = (c, 1) ∨ s' = (.arr c c, 1) := by
  obtain ⟨x, hx⟩ := lamV_syms _ recBody h
  cases x <;> simp [Val.syms] at hx <;> simp only [hx, true_or, or_true]

/-- The schematic step holds no token. -/
theorem natRecV_tok (c : Code) : tokS .nat ∉ (natRecV c).syms := by
  intro h
  rcases natRecV_syms h with e | e <;> simp [tokS] at e

/-- The schematic step's one layer, with `z` filled by `c`'s default member and
`s` by the constant function to it, costs at most `21`. -/
theorem natRecV_cost {c : Code} (hc : c = .nat ∨ c = .bool ∨ c = .tree) : StepCost .nat (natRecV c) 21 := by
  have hK : Code.Mem (.arr c c) (.fork .leaf c.dflt) := fun _ _ _ _ h => by cases h; exact Code.mem_dflt c
  have hne : (c, 1) ≠ (Code.arr c c, 1) := fun e => by
    have := congrArg (fun p => sizeOf p.1) e; simp at this <;> omega
  refine ⟨upd (upd (fun c' _ => c'.dflt) (c, 1) c.dflt) (.arr c c, 1) (.fork .leaf c.dflt), .fork .leaf .leaf,
    typed_upd (typed_upd typed_dflt (Code.mem_dflt c)) hK, fun n hn => ?_⟩
  have hfn : ∀ σ : Code → Nat → Tree, σ (.arr c c) 1 = .fork .leaf c.dflt →
      ∀ f, (f == .sym (.arr c c) 1) = true → ∃ t, inst σ dispAns f = .fork .leaf t := by
    intro σ hσ f hf
    simp only [beq_iff_eq] at hf
    subst hf
    exact ⟨_, hσ⟩
  cases hn with
  | zero =>
    exact doneWithin_cost (n := 100) (B := 21) (m := layerMk (natRecV c) (.known .leaf))
      (fns := fun f => f == .sym (.arr c c) 1)
      (σ := upd (upd (fun c' _ => c'.dflt) (c, 1) c.dflt) (.arr c c, 1) (.fork .leaf c.dflt))
      (by rcases hc with rfl | rfl | rfl <;> decide) (hfn _ (upd_same _ _ _))
  | @succ n' hn' =>
    have hn2 : ∀ s' ∈ (natRecV c).syms, (s'.1, s'.2) ≠ (Code.nat, 2) := by
      intro s' hs' e
      rcases natRecV_syms hs' with rfl | rfl <;> simp at e
    have hsame : inst (upd (upd (upd (fun c' _ => c'.dflt) (c, 1) c.dflt) (.arr c c, 1) (.fork .leaf c.dflt))
        (.nat, 2) n') dispAns (natRecV c) =
        inst (upd (upd (fun c' _ => c'.dflt) (c, 1) c.dflt) (.arr c c, 1) (.fork .leaf c.dflt)) dispAns
          (natRecV c) :=
      inst_congr _ fun s' hs' => upd_other (hn2 s' hs')
    have := doneWithin_cost (n := 100) (B := 21) (m := layerMk (natRecV c) (succV 1 (.sym .nat 2)))
      (fns := fun f => f == .sym (.arr c c) 1)
      (σ := upd (upd (upd (fun c' _ => c'.dflt) (c, 1) c.dflt) (.arr c c, 1) (.fork .leaf c.dflt)) (.nat, 2) n')
      (by rcases hc with rfl | rfl | rfl <;> decide)
      (hfn _ (by rw [upd_other (by simp), upd_same]))
    rw [instM_layerMk, hsame] at this
    simp only [succV, inst] at this
    exact this

/-- **The schematic search is in the class, at one level**: for `c` = `Nat`,
`Bool`, `Tree`. -/
theorem natRecV_structural {c : Code} (hc : c = .nat ∨ c = .bool ∨ c = .tree) :
    NatStructural c (natRecV c) 1 21 :=
  ⟨natRecV_tok c, natRecV_cost hc, by rcases hc with rfl | rfl | rfl <;> decide⟩

set_option maxRecDepth 100000 in
/-- So `natRec_search`'s proof holds at every depth from `2` and every fuel
from `110`, for each of the three codes. -/
theorem natRec_search_all {c : Code} (hc : c = .nat ∨ c = .bool ∨ c = .tree) {fuel D : Nat}
    (hf : 110 ≤ fuel) (hD : 2 ≤ D) : checkIndV .nat c (natRecV c) .leaf fuel D = .proved false :=
  (natRecV_structural hc).proved_mono (by rcases hc with rfl | rfl | rfl <;> decide) hf hD

/-! ## `nat_rec` members with known `z` and `s`

A member's search runs `s` on the neutral `tok n'`, so its fate is `s`'s:
with `s = succ ∘ succ` it is proved; with `s` the predecessor, a triage, the
run is stuck on the neutral and the search ends `Open` at every depth from `2`
and fuel from `110` (a stable verdict, neither out of depth nor out of fuel,
that is not a proof, although the claim holds); with `s` never finishing it is
out of fuel at every fuel (`natRec_member_open`). -/

/-- The predecessor as a triage: `pred 0 = 0`, `pred (n + 1) = n`. -/
def predT : Tree := .fork (.fork .leaf .leaf) (.fork .leaf idL)

/-- The predecessor maps naturals to naturals. -/
theorem predT_mem : Code.Mem (.arr .nat .nat) predT := by
  intro x hx r k h
  cases hx with
  | zero => cases h; exact IsNat.zero
  | succ hn =>
    cases h with
    | tfork h1 h2 =>
      cases h1
      rw [(h2.det (idL_eval _)).1]
      exact hn

/-- `nat_rec 0 (succ ∘ succ)`: one level, at most `23` a layer. -/
theorem natRec_succ2_structural : NatStructural .nat (.known (natRecH .leaf succ2)) 1 23 :=
  ⟨known_tok _, natCost_known _ 23 1 (by decide) (by decide), by decide⟩

/-- `nat_rec 0 pred`: one level (its successor run is stuck), at most `21` a layer. -/
theorem natRec_pred_structural : NatStructural .nat (.known (natRecH .leaf predT)) 1 21 :=
  ⟨known_tok _, natCost_known _ 21 1 (by decide) (by decide), by decide⟩

set_option maxRecDepth 100000 in
/-- **Members with known `s`**: `nat_rec 0 (succ ∘ succ)` is proved at every
depth from `2` and fuel from `120`; `nat_rec 0 pred` ends `Open`, stuck on the
neutral `tok n'`, at every depth from `2` and fuel from `110`, although the
claim holds (`natRec_sound` with `predT_mem`). -/
theorem natRec_members {fuel D : Nat} (hD : 2 ≤ D) :
    (120 ≤ fuel → checkInd .nat .nat (natRecH .leaf succ2) (fixD (natRecH .leaf succ2)) fuel D =
      .proved false) ∧
    (110 ≤ fuel → checkInd .nat .nat (natRecH .leaf predT) (fixD (natRecH .leaf predT)) fuel D =
      .open_ (.opaque (.app (tokV .nat) (.sym .nat 1)))) ∧
    (∀ n, IsNat n → ∀ r k, EvalDisp (fixD (natRecH .leaf predT)) n r k → IsNat r) := by
  refine ⟨fun hf => natRec_succ2_structural.proved_mono (by decide) hf hD, fun hf => ?_,
    natRec_sound (c := .nat) (.inl rfl) IsNat.zero predT_mem⟩
  unfold checkInd
  rw [(natRec_pred_structural.terminates _ hf hD).1]
  have e : checkIndV .nat .nat (.known (natRecH .leaf predT)) (fixD (natRecH .leaf predT)) fuel 2 =
      inSearch (indMk (.known (natRecH .leaf predT)) .nat) (indOk .nat .nat)
        (indGref (fixD (natRecH .leaf predT)) .nat fuel) .nat fuel 2 (.sym .nat 0) := rfl
  rw [e, inSearch_fuel_eq (G := MemIn .nat) memIn_subst
    (fun _ h => indRun_halted (known_tok _) natRec_pred_structural.cost (by omega) h) hf 2 _ (memIn_root .nat)]
  rfl

/-! ## `nat_rec` members: why the schematic search is the right statement

A member `nat_rec z s`, with `z` and `s` known trees, is searched by running
its step: on `succ n'` the step calls the token on `n'` and then runs `s` on the
neutral `tok n'`. That run is `s`'s own symbolic run on an opaque argument,
and `s` is any member of `c → c`, which is partial correctness: a function
that never finishes is a member. Then the successor branch never halts, and
the search ends "out of fuel" at every fuel, although the claim holds
(`natRec_sound`). -/

/-- `S I I`, that is `λw. w w`. -/
def selfApp : Tree := .fork (.stem idL) idL

/-- `λx. (λw. w w) (λw. w w)`: a function that never finishes. -/
def sOm : Tree := .fork (.stem (.fork .leaf selfApp)) (.fork .leaf selfApp)

/-- A run that does not halt makes the level "out of fuel". -/
theorem inSearch_open_fuel {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool} {dom : Code}
    {fuel : Nat} {inp : Val} (h : (smRun fuel (mk inp)).out.halted = false) (d : Nat) :
    inSearch mk ok gref dom fuel (d + 1) inp = .open_ .fuel := by
  rw [inSearch_body]
  unfold inBody
  rcases e : smRun fuel (mk inp) with ⟨o, k, cs⟩
  rw [e] at h
  cases o with
  | live m =>
    cases m with
    | done v => simp [Outcome.halted] at h
    | run _ _ _ => rfl
    | ret _ _ => rfl
  | need _ _ => simp [Outcome.halted] at h
  | stuck _ _ => simp [Outcome.halted] at h

/-- A state that is not `done` by its constructor. -/
theorem ne_done_of {X : SMachine} (h : (match X with | .done _ => true | _ => false) = false) :
    ∀ v, X ≠ .done v := by
  intro v e; subst e; simp at h

/-- The state `sOm`'s run on a symbol comes back to, every three steps. -/
def sOmCyc : SMachine := (smRun 2 (.run (.known sOm) (.sym .tree 0) [])).out.machine

/-- `sOm`'s run on a symbol never halts. -/
theorem sOm_loops : ∀ n, (smRun n (.run (.known sOm) (.sym .tree 0) [])).out.halted = false :=
  smRun_reach_cycle (a := 2) (p := 3) (X := sOmCyc) (by decide) (ne_done_of (by decide)) (by decide) (by decide)

/-- **`sOm` never finishes**, on any argument: its symbolic run on a symbol
cycles, and an instance that finished would give the symbolic run fuel enough
to halt (`smRun_fuel`). -/
theorem sOm_diverges (x r : Tree) (k : Nat) : ¬ EvalDisp sOm x r k := by
  intro h
  have hN : mSettle (mAdvance (instM (upd (fun c _ => c.dflt) (.tree, 0) x) dispAns
      (.run (.known sOm) (.sym .tree 0) [])) k) = .done r := by
    exact (h.reach []).1.trans (mSettle_done _)
  obtain ⟨-, -, hl⟩ := smRun_fuel (n := 5 * k + 3) (m := .run (.known sOm) (.sym .tree 0) [])
    dispAns_truthful hN (by simp [SMachine.weight, sStackW]; omega)
  have hloop := sOm_loops (5 * k + 3)
  rcases e : (smRun (5 * k + 3) (.run (.known sOm) (.sym .tree 0) [])).out with m' | ⟨s, m'⟩ | ⟨w, m'⟩
  · obtain ⟨v, rfl⟩ := hl m' e
    rw [e] at hloop; cases hloop
  · rw [e] at hloop; cases hloop
  · rw [e] at hloop; cases hloop

/-- So `sOm` is a member of every arrow code: `nat_rec z sOm` is in the class
of `natRec_sound`, for every `z` in `c`. -/
theorem sOm_mem (d c : Code) : Code.Mem (.arr d c) sOm := fun x _ r k h => absurd h (sOm_diverges x r k)

/-- The start of the member `nat_rec 0 sOm`'s search. -/
def omMk : Val → SMachine := indMk (.known (natRecH .leaf sOm)) .nat

/-- The state its successor branch comes back to, every three steps. -/
def omCyc : SMachine := (smRun 21 (omMk (.hfork (.known .leaf) (.sym .nat 1)))).out.machine

/-- The successor branch of `nat_rec 0 sOm` never halts. -/
theorem om_succ_loops : ∀ n, (smRun n (omMk (.hfork (.known .leaf) (.sym .nat 1)))).out.halted = false :=
  smRun_reach_cycle (a := 21) (p := 3) (X := omCyc) (by decide) (ne_done_of (by decide)) (by decide) (by decide)

/-- Its zero branch answers `0`. -/
theorem om_zero_run : smRun 17 (omMk (.known .leaf)) = ⟨.live (.done (.known .leaf)), 16, []⟩ := by decide

/-- **A member of the `nat_rec` class whose search is out of fuel at every fuel.** For
`nat_rec 0 sOm` (a member of the class `natRec_sound` proves, by `sOm_mem`),
the induction search at every depth from `2` and every fuel is "out of fuel":
the zero branch is proved, the successor branch runs `sOm` on `tok n'` and
cycles. So no fuel bound holds for the members of the `nat_rec` class; the
termination `natRec_search` proves is that of the one search with `z` and `s`
as symbols, where `s (tok n')` is a call, and the members are covered by its
soundness, not by searches of their own. -/
theorem natRec_member_open (F : Tree) {fuel D : Nat} (hD : 2 ≤ D) :
    checkInd .nat .nat (natRecH .leaf sOm) F fuel D = .open_ .fuel := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 2 := ⟨D - 2, by omega⟩
  show inSearch omMk (indOk .nat .nat) (indGref F .nat fuel) .nat fuel (D' + 1 + 1) (.sym .nat 0) = _
  by_cases hf : fuel < 16
  · exact inSearch_open_fuel
      ((by decide : ∀ n, n < 16 → (smRun n (omMk (.sym .nat 0))).out.halted = false) fuel hf) _
  · have hroot : inStep omMk (indOk .nat .nat) fuel (.sym .nat 0) = some (.nat, 0) := by
      rw [inStep_fuel_eq (fuel := 16) (by decide) (by omega)]
      decide
    rw [inSearch_split hroot]
    have hk : freshK (omMk (.sym .nat 0)) = 1 := by decide
    rw [hk]
    simp only [splitOn, Code.table, List.map, substV, ite_true]
    have hsucc := inSearch_open_fuel (gref := indGref F .nat fuel) (dom := .nat) (ok := indOk .nat .nat)
      (om_succ_loops fuel) D'
    rw [hsucc]
    by_cases hf1 : fuel < 17
    · rw [inSearch_open_fuel ((by decide : ∀ n, n < 17 → (smRun n (omMk (.known .leaf))).out.halted = false)
        fuel hf1) D']
      rfl
    · rw [inSearch_body, smRun_halted_mono (m := omMk (.known .leaf)) (a := 17)
        (by rw [om_zero_run]; rfl) (by omega), om_zero_run]
      rfl

/-- And the claim holds: `natRec_sound` covers `nat_rec 0 sOm`. -/
theorem natRec_member_holds : ∀ n, IsNat n → ∀ r k, EvalDisp (fixD (natRecH .leaf sOm)) n r k → IsNat r :=
  natRec_sound (c := .nat) (.inl rfl) IsNat.zero (sOm_mem .nat .nat)

/-- Hence `nat_rec 0 sOm` is in no `NatStructural` class: its one layer has no
cost bound. -/
theorem natRec_member_not_structural (L B : Nat) : ¬ NatStructural .nat (.known (natRecH .leaf sOm)) L B :=
  fun h => (h.terminates .leaf (D := L + 2) (Nat.le_refl _) (by omega)).2.2
    (natRec_member_open .leaf (by omega))

end SymM
end Tree
end TreeCalculus

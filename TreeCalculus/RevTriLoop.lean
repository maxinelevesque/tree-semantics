/-
# The two-way tree calculus: `tri` when `loop` is present

`RevFrag` proves `tri` necessary without `loop` (`tri_necessary_without_loop`) and
leaves the case with `loop` open: a loop's exit test is itself a branch. Without
`eval` this module settles it, in two parts. The loop's test replaces the leaf
branch of `tri` exactly; nothing replaces its split of stems from forks.

**The leaf branch is definable.** `tlL S` is a loop from `(△, (v, w))` with body
`(u, (v, w)) ↦ (△v, (u, S w))`. One step puts `△v` on the left, which is the end
tag exactly when `v = △`; otherwise a second step puts `△△` there. So the loop
takes one step when `v = △` and two otherwise, for every `v`, and applies `S` once
per step. Running the same loop without `S` backwards (`tlL idP`, reversed) then
removes the control part, which leaves `(v, S w)` when `v = △` and `(v, S (S w))`
otherwise (`tlCtl_iff`). With `S` a swap of two registers, this is a swap
controlled by the test. `tlIfLeaf a b` uses it to copy the outcome of the test
into a flag (`tlPhi`); to place the state, under a stem, in one of two registers
chosen by the flag, run `b` on the first register and `a` on the second (`on` runs
nothing on a leaf), and move it back (`tlDisp`); and to remove the flag with the
reversed copy, which fails unless the new left part is a leaf exactly when the old
one was. So `tlIfLeaf a b` runs `a` on `(△, r)` and `b` on `(t, r)` with `t ≠ △`,
with that exit assertion, and nothing else (`tlIfLeaf_iff`). It uses `seq`, `on`,
`loop` and the seven atoms other than `eval`, and no `tri` (`tlIfLeaf_iff_frag`).
Consequences:

- the conditional stem `(△, r) ↦ (△, r)`, `(△△, r) ↦ (△△, △r)`, for every `r`,
  without `tri` (`tlCondStem_frag`);
- `tri a b c` has exactly the runs of `tlIfLeaf a (tri elFail b c)`, so only the
  split of stems from forks needs `tri` (`tl_tri_iff`);
- a second test loop, which stops at once on `△△`, does without `tri` what
  `tri_necessary_without_loop` rules out without `loop` (`tri_without_loop_witness`).

**The split of stems from forks is not definable without `eval`.** The loop test
compares the left part with `△` and `△△`. A stem `△u` is `△△` only when `u = △`; a
fork is never a tag, and as a whole state it is tagged only when its left child
is `△` or `△△`. `tlRel k x x'` says that `x'` is `x` with some stems `△u` turned
into forks `(u', w)`; at budget `k + 1` the children `u`, `u'` must be related at
budget `k` and differ, and at budget `0` they are arbitrary. A program changes the
inside of such a node only through `on`, which costs one level of budget; atoms
that need a fork fail on the stem side, and `stemInv` fails on the fork side. At a
positive budget the children differ, so neither is a tag, and the loop test gives
the same answer on both sides (`tlRel_tagged`); runs are injective (`Run.inj`), so
the children still differ afterwards. Hence a program without `tri` and `eval`,
loops included, of `on`-depth at most `d`, maps inputs related at budget `d + 1`
to related outputs (`runC_tlRel`). The stem `tlS k` (`△△` under `k` more stems) and
the fork `tlF k` (`(△, △)` inside `k` forks with right part `△`) are related at
budget `k` (`tlRel_SF`). So:

- no program without `tri` and `eval` swaps the right part when the left part is
  `tlS k` and keeps it when the left part is `tlF k`, for every `k`
  (`tri_necessary_with_loop_noEval`); `k = d + 1` already fails
  (`tri_necessary_with_loop_at`). With `tri` one program does it for every `k`
  (`tlTriSwap_run`);
- no program without `tri` and `eval` has the runs of `tri idP (on idP swap) idP`
  (`tri_not_definable_noEval`).

`tri_necessary_without_loop` used the pair at `k = 0`, `△△` and `(△, △)`, which a
loop separates. What a loop cannot do is look at a stem whose child is not a
tag: to every test it looks like a fork.

* `tlOnDepth`, `tlRel`, `tlRel_tagged`, `runC_tlRel`   **without `tri` and `eval`,
                                  deep stems and forks look alike, loops included**
* `tlS`, `tlF`, `tri_necessary_with_loop_at`, `tri_necessary_with_loop_noEval`,
  `tlTriSwap_run`, `tri_not_definable_noEval`   **`tri` is necessary with `loop`,
                                  without `eval`**
* `tlB`, `tlL`, `tlCtl`, `tlCtl_iff`   the test loop and the controlled step
* `tlFlag`, `tlPhi`, `tlDisp`, `tlIfLeaf`, `tlIfLeaf_iff`, `tlIfLeaf_iff_frag`
                                  **the leaf branch without `tri`, exact**
* `tl_tri_iff`                    `tri` is its leaf branch plus a stem/fork split
* `tlCondStem`, `tlCondStem_frag`  the conditional stem
* `tlB2`, `tlWit`, `tri_without_loop_witness`   `tri_necessary_without_loop` needs
                                  its `hloop`
* `tl_restrict`, `tl_runC_iff_all`  runs of programs without `eval` in fragments

The negative results hold in every constructor fragment without `tri`, whatever it
allows of `seq`, `on` and `loop`, and for every set of atoms without `eval`. The
positive ones need `seq`, `on`, `loop` and the seven atoms other than `eval`
(`TlFrag`), for instance `fragNoTri`.

**Not proved here.** With both `loop` and `eval` the question stays open. `eval`
runs codes that the program builds while it runs, and their `on`-depth has no
bound, so a program can reach any depth inside a node and the budget argument
fails; I have neither a construction nor an invariant for that case. (Without
`loop`, with `eval`, `tri` is necessary by `RevFrag`.) `tlIfLeaf a b` is exact,
but its exit assertion is weaker than that of `tri a b b`: it does not keep stems
apart from forks, and by the theorem above no program without `tri` and `eval`
can. Whether a budget smaller than `d + 1` suffices for programs of `on`-depth `d`
is not checked.
-/
import TreeCalculus.RevEvalLoop

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Without `eval`, a deep stem and a deep fork look alike -/

/-- The nesting depth of `on`. -/
def tlOnDepth : Prog → Nat
  | .atom _ => 0
  | .seq a b => max (tlOnDepth a) (tlOnDepth b)
  | .tri a b c => max (tlOnDepth a) (max (tlOnDepth b) (tlOnDepth c))
  | .on a b => max (tlOnDepth a) (tlOnDepth b) + 1
  | .loop _ a => tlOnDepth a

/-- `tlRel k x x'`: `x'` is `x` with some stems `△u` turned into forks `(u', w)`.
At budget `k + 1` the children of such a pair must again be related at budget `k`
and differ; at budget `0` they are arbitrary. -/
inductive tlRel : Nat → Tree → Tree → Prop where
  | leaf {k : Nat} : tlRel k leaf leaf
  | stem {k : Nat} {a a' : Tree} : tlRel k a a' → tlRel k (stem a) (stem a')
  | fork {k : Nat} {a a' b b' : Tree} : tlRel k a a' → tlRel k b b' →
      tlRel k (fork a b) (fork a' b')
  | sf0 (u u' w : Tree) : tlRel 0 (stem u) (fork u' w)
  | sf {k : Nat} {u u' : Tree} (w : Tree) : tlRel k u u' → u ≠ u' →
      tlRel (k + 1) (stem u) (fork u' w)

theorem tlRel.refl (k : Nat) : ∀ t : Tree, tlRel k t t
  | .leaf => .leaf
  | .stem t => .stem (tlRel.refl k t)
  | .fork a b => .fork (tlRel.refl k a) (tlRel.refl k b)

theorem tlRel_leaf_right {k : Nat} {u : Tree} (h : tlRel k u leaf) : u = leaf := by
  cases h; rfl

theorem tlRel_leaf_left {k : Nat} {u : Tree} (h : tlRel k leaf u) : u = leaf := by
  cases h; rfl

theorem tlRel_stemLeaf_right {k : Nat} {u : Tree} (h : tlRel k u (stem leaf)) :
    u = stem leaf := by
  cases h with | stem g => rw [tlRel_leaf_right g]

/-- At a positive budget, related trees agree on being `△` and on being `△△`. -/
theorem tlRel_tag {k : Nat} {l l' : Tree} (h : tlRel (k + 1) l l') :
    (l = leaf ↔ l' = leaf) ∧ (l = stem leaf ↔ l' = stem leaf) := by
  cases h with
  | leaf => exact ⟨Iff.rfl, Iff.rfl⟩
  | stem g =>
    refine ⟨⟨(fun e => by cases e), (fun e => by cases e)⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
    · cases e; rw [tlRel_leaf_left g]
    · cases e; rw [tlRel_leaf_right g]
  | fork => exact ⟨⟨(fun e => by cases e), (fun e => by cases e)⟩,
      ⟨(fun e => by cases e), (fun e => by cases e)⟩⟩
  | sf w g hne =>
    refine ⟨⟨(fun e => by cases e), (fun e => by cases e)⟩, ⟨fun e => ?_, (fun e => by cases e)⟩⟩
    cases e
    exact absurd (tlRel_leaf_left g).symm hne

theorem tl_tag_cases (d : Bool) : endTag d = leaf ∨ endTag d = stem leaf := by
  cases d
  · exact .inr rfl
  · exact .inl rfl

/-- **The loop test cannot tell related states apart** at a positive budget. -/
theorem tlRel_tagged {k : Nat} {s s' : Tree} (h : tlRel (k + 1) s s') {t : Tree}
    (ht : t = leaf ∨ t = stem leaf) : Tagged t s ↔ Tagged t s' := by
  cases h with
  | leaf => exact Iff.rfl
  | stem _ => exact Iff.rfl
  | fork g _ =>
    show _ = t ↔ _ = t
    rcases ht with rfl | rfl
    · exact (tlRel_tag g).1
    · exact (tlRel_tag g).2
  | sf w g hne =>
    show False ↔ _ = t
    refine ⟨False.elim, fun e => ?_⟩
    subst e
    rcases ht with e | e
    · exact hne ((tlRel_leaf_right (e ▸ g)).trans e.symm)
    · exact hne ((tlRel_stemLeaf_right (e ▸ g)).trans e.symm)

private theorem runC_tlRel_aux {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (he : ok .eval = false) {P : Prog} {x y : Tree}
    (h : RunC okc ok P x y) : P.allowedC okc ok = true → ∀ d, tlOnDepth P ≤ d →
      ∀ x' y', RunC okc ok P x' y' → tlRel (d + 1) x x' → tlRel (d + 1) y y' := by
  induction h using RunC.rec (motive_2 := fun dd a x z _ => a.allowedC okc ok = true →
      ∀ d, tlOnDepth a ≤ d → ∀ x' z', IterC okc ok dd a x' z' → tlRel (d + 1) x x' →
        tlRel (d + 1) z z') with
  | swap u v _ =>
    intro _ d _ x' y' h' hR
    cases hR with | fork g1 g2 => cases h'; exact .fork g2 g1
  | assoc u v w _ =>
    intro _ d _ x' y' h' hR
    cases hR with
    | fork g1 g3 => cases g1 with | fork g1 g2 => cases h'; exact .fork g1 (.fork g2 g3)
  | assocInv u v w _ =>
    intro _ d _ x' y' h' hR
    cases hR with
    | fork g1 g2 => cases g2 with | fork g2 g3 => cases h'; exact .fork (.fork g1 g2) g3
  | stem x _ => intro _ d _ x' y' h' hR; cases h'; exact .stem hR
  | stemInv x _ =>
    intro _ d _ x' y' h' hR
    cases hR with
    | stem g => cases h'; exact g
    | sf w g _ => cases h'
  | unit x _ => intro _ d _ x' y' h' hR; cases h'; exact .fork .leaf hR
  | unitInv x _ =>
    intro _ d _ x' y' h' hR
    cases hR with | fork g1 g2 => cases g1; cases h'; exact g2
  | eval h => rw [he] at h; cases h
  | seq _ _ ih ih' =>
    intro hP d hd x' y' h' hR
    simp only [Prog.allowedC, Bool.and_eq_true] at hP
    have hd' := Nat.max_le.mp hd
    cases h' with
    | seq h1' h2' => exact ih' hP.2 d hd'.2 _ _ h2' (ih hP.1.2 d hd'.1 _ _ h1' hR)
  | triL => intro hP; simp [Prog.allowedC, htri] at hP
  | triS => intro hP; simp [Prog.allowedC, htri] at hP
  | triF => intro hP; simp [Prog.allowedC, htri] at hP
  | onL => intro _ d _ x' y' h' hR; cases hR; cases h'; exact .leaf
  | @onS a b u u₁ hr ih =>
    intro hP d hd x' y' h' hR
    simp only [Prog.allowedC, Bool.and_eq_true] at hP
    obtain ⟨d₀, rfl⟩ : ∃ d₀, d = d₀ + 1 := ⟨d - 1, by simp only [tlOnDepth] at hd; omega⟩
    have hda : tlOnDepth a ≤ d₀ := (Nat.max_le.mp (Nat.le_of_succ_le_succ hd)).1
    cases hR with
    | stem g => cases h' with | onS h1' => exact .stem (ih hP.1.2 (d₀ + 1) (by omega) _ _ h1' g)
    | sf w g hne =>
      cases h' with
      | onF h1' _ =>
        refine .sf _ (ih hP.1.2 d₀ hda _ _ h1' g) ?_
        intro e; subst e; exact hne (Run.inj hr.toRun h1'.toRun)
  | @onF a b u v u₁ v₁ _ _ ih ih' =>
    intro hP d hd x' y' h' hR
    simp only [Prog.allowedC, Bool.and_eq_true] at hP
    have hd' : tlOnDepth a ≤ d ∧ tlOnDepth b ≤ d := by
      simp only [tlOnDepth] at hd; exact Nat.max_le.mp (by omega)
    cases hR with
    | fork g1 g2 =>
      cases h' with
      | onF h1' h2' => exact .fork (ih hP.1.2 d hd'.1 _ _ h1' g1) (ih' hP.2 d hd'.2 _ _ h2' g2)
  | loop _ _ ih =>
    intro hP d hd x' y' h' hR
    simp only [Prog.allowedC, Bool.and_eq_true] at hP
    cases h' with | loop _ hi' => exact ih hP.2 d hd _ _ hi' hR
  | @done dd a x z _ ht ih =>
    rename_i hP d hd x' z' h' hR
    cases h' with
    | done hr' _ => exact ih hP d hd _ _ hr' hR
    | step hr' hn' _ _ =>
      exact absurd ((tlRel_tagged (ih hP d hd _ _ hr' hR) (tl_tag_cases dd)).1 ht) hn'
  | @step dd a x y z _ hn _ _ ih ih' =>
    rename_i hP d hd x' z' h' hR
    cases h' with
    | done hr' ht' =>
      exact absurd ((tlRel_tagged (ih hP d hd _ _ hr' hR) (tl_tag_cases dd)).2 ht') hn
    | step hr' _ _ hi' => exact ih' hP d hd _ _ hi' (ih hP d hd _ _ hr' hR)

/-- **Without `tri` and `eval`, loops included, related inputs give related
outputs**, at any budget above the `on`-depth of the program. -/
theorem runC_tlRel {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (he : ok .eval = false) {P : Prog}
    (hP : P.allowedC okc ok = true) {d : Nat} (hd : tlOnDepth P ≤ d) {x y x' y' : Tree}
    (h : RunC okc ok P x y) (h' : RunC okc ok P x' y') (hR : tlRel (d + 1) x x') :
    tlRel (d + 1) y y' :=
  runC_tlRel_aux htri he h hP d hd x' y' h' hR

/-- A stem at depth `k`: `△△`, then `△` in front, `k` times. -/
def tlS : Nat → Tree
  | 0 => stem leaf
  | n + 1 => stem (tlS n)

/-- Its partner: `(△, △)`, then `(·, △)` around it, `k` times. -/
def tlF : Nat → Tree
  | 0 => fork leaf leaf
  | n + 1 => fork (tlF n) leaf

theorem tlS_ne_tlF : ∀ k, tlS k ≠ tlF k
  | 0 => by intro h; cases h
  | _ + 1 => by intro h; cases h

/-- `tlS k` and `tlF k` are related at budget `k`: every stem of `tlS k` is a
fork in `tlF k`. -/
theorem tlRel_SF : ∀ k, tlRel k (tlS k) (tlF k)
  | 0 => .sf0 leaf leaf leaf
  | k + 1 => .sf leaf (tlRel_SF k) (tlS_ne_tlF k)

theorem tlS_stem : ∀ k, ∃ t, tlS k = stem t
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem tlF_fork : ∀ k, ∃ a b, tlF k = fork a b
  | 0 => ⟨_, _, rfl⟩
  | _ + 1 => ⟨_, _, rfl⟩

/-- The right parts of `tri_necessary_without_loop`: `(△, △△)` and its swap. -/
def tlR0 : Tree := fork leaf (stem leaf)
def tlR1 : Tree := fork (stem leaf) leaf

/-- **Without `tri` and `eval`, `loop` does not replace `tri`**, explicit form: a
program of `on`-depth `d` does not swap the right part when the left part is the
stem `tlS (d + 1)` and keep it when the left part is the fork `tlF (d + 1)`. -/
theorem tri_necessary_with_loop_at {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (he : ok .eval = false) {P : Prog}
    (hP : P.allowedC okc ok = true) :
    ¬ (RunC okc ok P (fork (tlS (tlOnDepth P + 1)) tlR0) (fork (tlS (tlOnDepth P + 1)) tlR1) ∧
        RunC okc ok P (fork (tlF (tlOnDepth P + 1)) tlR0)
          (fork (tlF (tlOnDepth P + 1)) tlR0)) := fun ⟨h, h'⟩ => by
  have := runC_tlRel htri he hP (Nat.le_refl _) h h' (.fork (tlRel_SF _) (tlRel.refl _ _))
  cases this with | fork _ g => cases g with | fork g _ => cases g

/-- **Without `tri` and `eval`, `tri` is necessary even with `loop`.** No program
of the fragment swaps the right part when the left part is `tlS k` and keeps it
when the left part is `tlF k`, for every `k`. -/
theorem tri_necessary_with_loop_noEval {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (he : ok .eval = false) {P : Prog}
    (hP : P.allowedC okc ok = true) :
    ¬ ∀ k, RunC okc ok P (fork (tlS k) tlR0) (fork (tlS k) tlR1) ∧
        RunC okc ok P (fork (tlF k) tlR0) (fork (tlF k) tlR0) := fun h =>
  tri_necessary_with_loop_at htri he hP (h _)

/-- The `tri` program of `tri_sufficient`. -/
def tlTriSwap : Prog := .tri idP (.on idP (.atom .swap)) idP

/-- With `tri` it is one program, for every `k`. -/
theorem tlTriSwap_run {okc : Con → Bool} {ok : Atom → Bool} (hs : ok .stem = true)
    (hsi : ok .stemInv = true) (hsw : ok .swap = true) (k : Nat) :
    RunC okc ok tlTriSwap (fork (tlS k) tlR0) (fork (tlS k) tlR1) ∧
      RunC okc ok tlTriSwap (fork (tlF k) tlR0) (fork (tlF k) tlR0) := by
  have hid : ∀ t, RunC okc ok idP t t := fun t => .seq (.stem t hs) (.stemInv t hsi)
  obtain ⟨t, ht⟩ := tlS_stem k
  obtain ⟨a, b, hab⟩ := tlF_fork k
  rw [ht, hab]
  exact ⟨.triS (.onF (hid _) (.swap _ _ hsw)), .triF (hid _)⟩

/-- **`tri` is not definable from the rest without `eval`**: no program without
`tri` and `eval` (with `loop`) has the runs of `tlTriSwap`. -/
theorem tri_not_definable_noEval {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (he : ok .eval = false) (hs : ok .stem = true)
    (hsi : ok .stemInv = true) (hsw : ok .swap = true) {P : Prog}
    (hP : P.allowedC okc ok = true) :
    ¬ ∀ x y, RunC okc ok P x y ↔ RunC okc ok tlTriSwap x y := fun h =>
  tri_necessary_with_loop_noEval htri he hP fun k =>
    ⟨(h _ _).2 (tlTriSwap_run hs hsi hsw k).1, (h _ _).2 (tlTriSwap_run hs hsi hsw k).2⟩

/-! ## The leaf branch of `tri` is definable from `loop` -/

section Pos
variable {okc : Con → Bool}

theorem tl_idP {x y : Tree} (h : RunC okc all idP x y) : y = x := (elC_idP x y).1 h

theorem tl_xchg_iff (x y : Tree) :
    RunC okc all xchg x y ↔ ∃ u v w, x = fork u (fork v w) ∧ y = fork v (fork u w) := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      cases h1 with
      | assocInv u v w _ =>
        cases h2 with
        | seq h3 h4 =>
          cases h3 with
          | onF h5 h6 =>
            cases h5
            cases tl_idP h6
            cases h4
            exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨u, v, w, rfl, rfl⟩
    exact .seq (.assocInv _ _ _ rfl) (.seq (.onF (.swap _ _ rfl) (fragIdR _)) (.assoc _ _ _ rfl))

/-- The loop body: `(u, (v, w)) ↦ (△v, (u, S w))`. -/
def tlB (S : Prog) : Prog :=
  .seq xchg (.seq (.on (.atom .stem) idP) (.on idP (.on idP S)))

theorem tlB_iff (S : Prog) (s s' : Tree) :
    RunC okc all (tlB S) s s' ↔ ∃ u v w w', s = fork u (fork v w) ∧ RunC okc all S w w' ∧
      s' = fork (stem v) (fork u w') := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      obtain ⟨u, v, w, rfl, rfl⟩ := (tl_xchg_iff _ _).1 h1
      cases h2 with
      | seq h3 h4 =>
        cases h3 with
        | onF h5 h6 =>
          cases h5
          cases tl_idP h6
          cases h4 with
          | onF h7 h8 =>
            cases tl_idP h7
            cases h8 with
            | onF h9 h10 =>
              cases tl_idP h9
              exact ⟨_, _, _, _, rfl, h10, rfl⟩
  · rintro ⟨u, v, w, w', rfl, hS, rfl⟩
    exact .seq ((tl_xchg_iff _ _).2 ⟨_, _, _, rfl, rfl⟩)
      (.seq (.onF (.stem _ rfl) (fragIdR _)) (.onF (fragIdR _) (.onF (fragIdR _) hS)))

/-- **The test loop.** From `(△, (v, w))` it stops after one step if `v = △`
and after two otherwise, applying `S` to `w` once per step. -/
def tlL (S : Prog) : Prog := .loop false (tlB S)

theorem tlL_iff (S : Prog) (x z : Tree) :
    RunC okc all (tlL S) x z ↔ ∃ v w, x = fork leaf (fork v w) ∧
      ((v = leaf ∧ ∃ w₁, RunC okc all S w w₁ ∧ z = fork (stem leaf) (fork leaf w₁)) ∨
       (v ≠ leaf ∧ ∃ w₁ w₂, RunC okc all S w w₁ ∧ RunC okc all S w₁ w₂ ∧
          z = fork (stem leaf) (fork (stem v) w₂))) := by
  constructor
  · intro h
    cases h with
    | loop hx hi =>
      cases hi with
      | done hr ht =>
        obtain ⟨u, v, w, w₁, rfl, hS, rfl⟩ := (tlB_iff S _ _).1 hr
        simp only [Tagged, startTag, endTag, Tree.stem.injEq] at hx ht
        subst hx ht
        exact ⟨leaf, w, rfl, .inl ⟨rfl, w₁, hS, rfl⟩⟩
      | step hr hn _ hi₂ =>
        obtain ⟨u, v, w, w₁, rfl, hS, rfl⟩ := (tlB_iff S _ _).1 hr
        simp only [Tagged, startTag, endTag, Tree.stem.injEq] at hx hn
        subst hx
        cases hi₂ with
        | done hr₂ _ =>
          obtain ⟨u', v', w', w₂, e, hS₂, rfl⟩ := (tlB_iff S _ _).1 hr₂
          cases e
          exact ⟨v, w, rfl, .inr ⟨hn, w₁, w₂, hS, hS₂, rfl⟩⟩
        | step hr₂ hn₂ _ _ =>
          obtain ⟨u', v', w', w₂, e, _, rfl⟩ := (tlB_iff S _ _).1 hr₂
          cases e
          exact absurd rfl hn₂
  · rintro ⟨v, w, rfl, ⟨rfl, w₁, hS, rfl⟩ | ⟨hv, w₁, w₂, hS, hS₂, rfl⟩⟩
    · exact .loop rfl (.done ((tlB_iff S _ _).2 ⟨_, _, _, _, rfl, hS, rfl⟩) rfl)
    · refine .loop rfl (.step ((tlB_iff S _ _).2 ⟨_, _, _, _, rfl, hS, rfl⟩) ?_ ?_
        (.done ((tlB_iff S _ _).2 ⟨_, _, _, _, rfl, hS₂, rfl⟩) rfl))
      · intro e; exact hv (Tree.stem.inj e)
      · intro e; cases e

/-- **The controlled step.** `(v, w) ↦ (v, S w)` if `v = △`, and `(v, S (S w))`
otherwise: run the test loop with `S`, then undo its control part with the
reversed test loop without `S`. -/
def tlCtl (S : Prog) : Prog :=
  .seq (.atom .unit) (.seq (tlL S) (.seq (tlL idP).rev (.atom .unitInv)))

theorem tlCtl_iff (S : Prog) (x y : Tree) :
    RunC okc all (tlCtl S) x y ↔ ∃ v w, x = fork v w ∧
      ((v = leaf ∧ ∃ w₁, RunC okc all S w w₁ ∧ y = fork v w₁) ∨
       (v ≠ leaf ∧ ∃ w₁ w₂, RunC okc all S w w₁ ∧ RunC okc all S w₁ w₂ ∧ y = fork v w₂)) := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      cases h1
      cases h2 with
      | seq h3 h4 =>
        cases h4 with
        | seq h5 h6 =>
          cases h6
          have h5' := (elC_rev_iff all_rev).1 h5
          obtain ⟨v, w, e, hc⟩ := (tlL_iff S _ _).1 h3
          cases e
          obtain ⟨v', w', e', hc'⟩ := (tlL_iff idP _ _).1 h5'
          cases e'
          rcases hc with ⟨rfl, w₁, hS, rfl⟩ | ⟨hv, w₁, w₂, hS, hS₂, rfl⟩ <;>
            rcases hc' with ⟨rfl, w₁', hI, e⟩ | ⟨hv', w₁', w₂', hI, hI₂, e⟩
          · cases tl_idP hI
            cases e
            exact ⟨leaf, w, rfl, .inl ⟨rfl, _, hS, rfl⟩⟩
          · cases e
          · cases e
          · cases tl_idP hI
            cases tl_idP hI₂
            cases e
            exact ⟨v, w, rfl, .inr ⟨hv, _, _, hS, hS₂, rfl⟩⟩
  · rintro ⟨v, w, rfl, ⟨rfl, w₁, hS, rfl⟩ | ⟨hv, w₁, w₂, hS, hS₂, rfl⟩⟩
    · exact .seq (.unit _ rfl) (.seq ((tlL_iff S _ _).2 ⟨leaf, w, rfl, .inl ⟨rfl, w₁, hS, rfl⟩⟩)
        (.seq ((elC_rev_iff all_rev).2
          ((tlL_iff idP _ _).2 ⟨leaf, w₁, rfl, .inl ⟨rfl, w₁, fragIdR _, rfl⟩⟩))
          (.unitInv _ rfl)))
    · exact .seq (.unit _ rfl)
        (.seq ((tlL_iff S _ _).2 ⟨v, w, rfl, .inr ⟨hv, w₁, w₂, hS, hS₂, rfl⟩⟩)
        (.seq ((elC_rev_iff all_rev).2
          ((tlL_iff idP _ _).2 ⟨v, w₂, rfl, .inr ⟨hv, w₂, w₂, fragIdR _, fragIdR _, rfl⟩⟩))
          (.unitInv _ rfl)))

/-- Swap the two registers: `(f, (p, q)) ↦ (f, (q, p))`. -/
def tlSw : Prog := .on idP (.atom .swap)

theorem tlSw_fork (f p q y : Tree) :
    RunC okc all tlSw (fork f (fork p q)) y ↔ y = fork f (fork q p) := by
  constructor
  · intro h
    cases h with
    | onF h1 h2 => cases tl_idP h1; cases h2; rfl
  · rintro rfl; exact .onF (fragIdR _) (.swap _ _ rfl)

theorem tlCtlSw_leaf (f p q y : Tree) :
    RunC okc all (tlCtl tlSw) (fork leaf (fork f (fork p q))) y ↔
      y = fork leaf (fork f (fork q p)) := by
  rw [tlCtl_iff]
  constructor
  · rintro ⟨v, w, e, ⟨_, w₁, hS, rfl⟩ | ⟨hv, _⟩⟩
    · cases e; rw [(tlSw_fork _ _ _ _).1 hS]
    · cases e; exact absurd rfl hv
  · rintro rfl; exact ⟨leaf, _, rfl, .inl ⟨rfl, _, (tlSw_fork _ _ _ _).2 rfl, rfl⟩⟩

theorem tlCtlSw_ne {v : Tree} (hv : v ≠ leaf) (f p q y : Tree) :
    RunC okc all (tlCtl tlSw) (fork v (fork f (fork p q))) y ↔
      y = fork v (fork f (fork p q)) := by
  rw [tlCtl_iff]
  constructor
  · rintro ⟨v', w, e, ⟨rfl, _⟩ | ⟨_, w₁, w₂, hS, hS₂, rfl⟩⟩
    · cases e; exact absurd rfl hv
    · cases e
      cases (tlSw_fork _ _ _ _).1 hS
      rw [(tlSw_fork _ _ _ _).1 hS₂]
  · rintro rfl
    exact ⟨v, _, rfl, .inr ⟨hv, _, _, (tlSw_fork _ _ _ _).2 rfl, (tlSw_fork _ _ _ _).2 rfl, rfl⟩⟩

/-! ### Copying the test outcome, dispatching, uncopying -/

/-- The flag of a left part: `(△, △△)` for `△`, `(△△, △)` otherwise. -/
def tlFlag (t : Tree) : Tree := if t = leaf then fork leaf (stem leaf) else fork (stem leaf) leaf

theorem tlFlag_leaf : tlFlag leaf = fork leaf (stem leaf) := by simp [tlFlag]

theorem tlFlag_ne {t : Tree} (h : t ≠ leaf) : tlFlag t = fork (stem leaf) leaf := by
  simp [tlFlag, h]

/-- `(t, (r, fl)) ↦ (fl, (t, r))`. -/
def tlTuck : Prog := .seq tlSw xchg

theorem tlTuck_iff (t r fl y : Tree) :
    RunC okc all tlTuck (fork t (fork r fl)) y ↔ y = fork fl (fork t r) := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      cases (tlSw_fork _ _ _ _).1 h1
      obtain ⟨_, _, _, e, rfl⟩ := (tl_xchg_iff _ _).1 h2
      cases e; rfl
  · rintro rfl
    exact .seq ((tlSw_fork _ _ _ _).2 rfl) ((tl_xchg_iff _ _).2 ⟨_, _, _, rfl, rfl⟩)

/-- **Copy the test outcome.** `(t, r) ↦ (tlFlag t, (t, r))`. -/
def tlPhi : Prog :=
  .seq (.atom .swap) <| .seq (.on (.seq (pushConst (fork (stem leaf) leaf)) (.atom .swap)) idP) <|
    .seq (.atom .swap) <| .seq (tlCtl tlSw) tlTuck

theorem tlPhi_iff (x y : Tree) :
    RunC okc all tlPhi x y ↔ ∃ t r, x = fork t r ∧ y = fork (tlFlag t) (fork t r) := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      cases h1 with
      | swap t r _ =>
        cases h2 with
        | seq h3 h4 =>
          cases h3 with
          | onF h5 h6 =>
            cases tl_idP h6
            cases h5 with
            | seq h7 h8 =>
              cases (elC_push _ _ _).1 h7
              cases h8
              cases h4 with
              | seq h9 h10 =>
                cases h9
                cases h10 with
                | seq h11 h12 =>
                  by_cases ht : t = leaf
                  · subst ht
                    cases (tlCtlSw_leaf _ _ _ _).1 h11
                    rw [(tlTuck_iff _ _ _ _).1 h12]
                    exact ⟨leaf, r, rfl, by rw [tlFlag_leaf]⟩
                  · cases (tlCtlSw_ne ht _ _ _ _).1 h11
                    rw [(tlTuck_iff _ _ _ _).1 h12]
                    exact ⟨t, r, rfl, by rw [tlFlag_ne ht]⟩
  · rintro ⟨t, r, rfl, rfl⟩
    refine .seq (.swap _ _ rfl) (.seq (.onF (.seq ((elC_push _ _ _).2 rfl) (.swap _ _ rfl))
      (fragIdR _)) (.seq (.swap _ _ rfl) ?_))
    by_cases ht : t = leaf
    · subst ht
      rw [tlFlag_leaf]
      exact .seq ((tlCtlSw_leaf _ _ _ _).2 rfl) ((tlTuck_iff _ _ _ _).2 rfl)
    · rw [tlFlag_ne ht]
      exact .seq ((tlCtlSw_ne ht _ _ _ _).2 rfl) ((tlTuck_iff _ _ _ _).2 rfl)

/-- `((f₁, f₂), x) ↦ (f₁, (f₂, (△x, △)))`. -/
def tlD1 : Prog :=
  .seq (.atom .assoc) (.on idP (.on idP (.seq (.atom .stem) (.seq (.atom .unit) (.atom .swap)))))

theorem tlD1_iff (z y : Tree) :
    RunC okc all tlD1 z y ↔ ∃ f₁ f₂ x, z = fork (fork f₁ f₂) x ∧
      y = fork f₁ (fork f₂ (fork (stem x) leaf)) := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      cases h1 with
      | assoc u v w _ =>
        cases h2 with
        | onF h3 h4 =>
          cases tl_idP h3
          cases h4 with
          | onF h5 h6 =>
            cases tl_idP h5
            cases h6 with
            | seq h7 h8 =>
              cases h7
              cases h8 with
              | seq h9 h10 =>
                cases h9; cases h10
                exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨f₁, f₂, x, rfl, rfl⟩
    exact .seq (.assoc _ _ _ rfl) (.onF (fragIdR _) (.onF (fragIdR _)
      (.seq (.stem _ rfl) (.seq (.unit _ rfl) (.swap _ _ rfl)))))

/-- Run `b` on a stem in the first register and `a` on a stem in the second; a
leaf register runs nothing. -/
def tlD3 (a b : Prog) : Prog := .on idP (.on idP (.on (.on b idP) (.on a idP)))

theorem tlD3_leaf (a b : Prog) (f₁ f₂ x y : Tree) :
    RunC okc all (tlD3 a b) (fork f₁ (fork f₂ (fork leaf (stem x)))) y ↔
      ∃ y₀, RunC okc all a x y₀ ∧ y = fork f₁ (fork f₂ (fork leaf (stem y₀))) := by
  constructor
  · intro h
    cases h with
    | onF h1 h2 =>
      cases tl_idP h1
      cases h2 with
      | onF h3 h4 =>
        cases tl_idP h3
        cases h4 with
        | onF h5 h6 =>
          cases h5
          cases h6 with
          | onS h7 => exact ⟨_, h7, rfl⟩
  · rintro ⟨y₀, h, rfl⟩
    exact .onF (fragIdR _) (.onF (fragIdR _) (.onF .onL (.onS h)))

theorem tlD3_stem (a b : Prog) (f₁ f₂ x y : Tree) :
    RunC okc all (tlD3 a b) (fork f₁ (fork f₂ (fork (stem x) leaf))) y ↔
      ∃ y₀, RunC okc all b x y₀ ∧ y = fork f₁ (fork f₂ (fork (stem y₀) leaf)) := by
  constructor
  · intro h
    cases h with
    | onF h1 h2 =>
      cases tl_idP h1
      cases h2 with
      | onF h3 h4 =>
        cases tl_idP h3
        cases h4 with
        | onF h5 h6 =>
          cases h6
          cases h5 with
          | onS h7 => exact ⟨_, h7, rfl⟩
  · rintro ⟨y₀, h, rfl⟩
    exact .onF (fragIdR _) (.onF (fragIdR _) (.onF (.onS h) .onL))

/-- **Dispatch on a flag.** On `((f₁, f₂), x)`: put `△x` in the first of two
registers, swap them under control of `f₁`, run `b` on the first register and `a`
on the second (only the one holding a stem runs), swap back, unpack. -/
def tlDisp (a b : Prog) : Prog :=
  .seq tlD1 (.seq (tlCtl tlSw) (.seq (tlD3 a b) (.seq (tlCtl tlSw) tlD1.rev)))

theorem tlDisp_iff (a b : Prog) (z y : Tree) :
    RunC okc all (tlDisp a b) z y ↔ ∃ f₁ f₂ x y₀, z = fork (fork f₁ f₂) x ∧
      y = fork (fork f₁ f₂) y₀ ∧
      ((f₁ = leaf ∧ RunC okc all a x y₀) ∨ (f₁ ≠ leaf ∧ RunC okc all b x y₀)) := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      obtain ⟨f₁, f₂, x, rfl, rfl⟩ := (tlD1_iff _ _).1 h1
      cases h2 with
      | seq h3 h4 =>
        cases h4 with
        | seq h5 h6 =>
          cases h6 with
          | seq h7 h8 =>
            obtain ⟨g₁, g₂, y₀, rfl, e⟩ := (tlD1_iff _ _).1 ((elC_rev_iff all_rev).1 h8)
            by_cases hf : f₁ = leaf
            · subst hf
              cases (tlCtlSw_leaf _ _ _ _).1 h3
              obtain ⟨y₁, hy, rfl⟩ := (tlD3_leaf _ _ _ _ _ _).1 h5
              cases (tlCtlSw_leaf _ _ _ _).1 h7
              cases e
              exact ⟨leaf, f₂, x, _, rfl, rfl, .inl ⟨rfl, hy⟩⟩
            · cases (tlCtlSw_ne hf _ _ _ _).1 h3
              obtain ⟨y₁, hy, rfl⟩ := (tlD3_stem _ _ _ _ _ _).1 h5
              cases (tlCtlSw_ne hf _ _ _ _).1 h7
              cases e
              exact ⟨f₁, f₂, x, _, rfl, rfl, .inr ⟨hf, hy⟩⟩
  · rintro ⟨f₁, f₂, x, y₀, rfl, rfl, ⟨rfl, ha⟩ | ⟨hf, hb⟩⟩
    · exact .seq ((tlD1_iff _ _).2 ⟨_, _, _, rfl, rfl⟩)
        (.seq ((tlCtlSw_leaf _ _ _ _).2 rfl) (.seq ((tlD3_leaf _ _ _ _ _ _).2 ⟨_, ha, rfl⟩)
        (.seq ((tlCtlSw_leaf _ _ _ _).2 rfl)
          ((elC_rev_iff all_rev).2 ((tlD1_iff _ _).2 ⟨_, _, _, rfl, rfl⟩)))))
    · exact .seq ((tlD1_iff _ _).2 ⟨_, _, _, rfl, rfl⟩)
        (.seq ((tlCtlSw_ne hf _ _ _ _).2 rfl) (.seq ((tlD3_stem _ _ _ _ _ _).2 ⟨_, hb, rfl⟩)
        (.seq ((tlCtlSw_ne hf _ _ _ _).2 rfl)
          ((elC_rev_iff all_rev).2 ((tlD1_iff _ _).2 ⟨_, _, _, rfl, rfl⟩)))))

/-- **Branch on whether the left part is a leaf, without `tri`.** Copy the test
outcome (`tlPhi`), dispatch on the copy (`tlDisp`), and uncopy it from the new
state with the reversed copy, which checks that the new left part is again a
leaf exactly when the old one was. -/
def tlIfLeaf (a b : Prog) : Prog := .seq tlPhi (.seq (tlDisp a b) tlPhi.rev)

/-- **`tlIfLeaf a b` is exact**: on `(t, r)` it runs `a` if `t = △` and `b`
otherwise, and the output's left part must be `△` exactly when `t` is. -/
theorem tlIfLeaf_iff (a b : Prog) (x y : Tree) :
    RunC okc all (tlIfLeaf a b) x y ↔ ∃ t r t' r', x = fork t r ∧ y = fork t' r' ∧
      ((t = leaf ∧ t' = leaf ∧ RunC okc all a x y) ∨
       (t ≠ leaf ∧ t' ≠ leaf ∧ RunC okc all b x y)) := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      obtain ⟨t, r, rfl, rfl⟩ := (tlPhi_iff _ _).1 h1
      cases h2 with
      | seq h3 h4 =>
        obtain ⟨f₁, f₂, x, y₀, e1, rfl, hc⟩ := (tlDisp_iff _ _ _ _).1 h3
        obtain ⟨t', r', rfl, e2⟩ := (tlPhi_iff _ _).1 ((elC_rev_iff all_rev).1 h4)
        simp only [Tree.fork.injEq] at e1 e2
        obtain ⟨ef, rfl⟩ := e1
        obtain ⟨ef', rfl⟩ := e2
        refine ⟨t, r, t', r', rfl, rfl, ?_⟩
        by_cases ht : t = leaf <;> by_cases ht' : t' = leaf
        · rw [ht, tlFlag_leaf] at ef
          simp only [Tree.fork.injEq] at ef
          rcases hc with ⟨_, ha⟩ | ⟨hf, _⟩
          · exact .inl ⟨ht, ht', ha⟩
          · exact absurd ef.1.symm hf
        · rw [ht, tlFlag_leaf] at ef
          rw [tlFlag_ne ht'] at ef'
          rw [← ef] at ef'
          cases ef'
        · rw [tlFlag_ne ht] at ef
          rw [ht', tlFlag_leaf] at ef'
          rw [← ef] at ef'
          cases ef'
        · rw [tlFlag_ne ht] at ef
          simp only [Tree.fork.injEq] at ef
          rcases hc with ⟨hf, _⟩ | ⟨_, hb⟩
          · rw [← ef.1] at hf; cases hf
          · exact .inr ⟨ht, ht', hb⟩
  · rintro ⟨t, r, t', r', rfl, rfl, ⟨rfl, rfl, ha⟩ | ⟨ht, ht', hb⟩⟩
    · have h1 := (tlPhi_iff (okc := okc) (fork leaf r) _).2 ⟨leaf, r, rfl, rfl⟩
      have h3 := (tlPhi_iff (okc := okc) (fork leaf r') _).2 ⟨leaf, r', rfl, rfl⟩
      rw [tlFlag_leaf] at h1 h3
      exact .seq h1 (.seq ((tlDisp_iff _ _ _ _).2 ⟨_, _, _, _, rfl, rfl, .inl ⟨rfl, ha⟩⟩)
        ((elC_rev_iff all_rev).2 h3))
    · have h1 := (tlPhi_iff (okc := okc) (fork t r) _).2 ⟨t, r, rfl, rfl⟩
      have h3 := (tlPhi_iff (okc := okc) (fork t' r') _).2 ⟨t', r', rfl, rfl⟩
      rw [tlFlag_ne ht] at h1
      rw [tlFlag_ne ht'] at h3
      exact .seq h1 (.seq ((tlDisp_iff _ _ _ _).2 ⟨_, _, _, _, rfl, rfl,
        .inr ⟨(fun e => by cases e), hb⟩⟩) ((elC_rev_iff all_rev).2 h3))

end Pos

section Pos2
variable {okc : Con → Bool}

/-- **Only the stem/fork split of `tri` needs `tri`**: `tri a b c` has the runs of
`tlIfLeaf a (tri elFail b c)`, whose own test is the loop's, and whose `tri` is
reached only on a stem or a fork. -/
theorem tl_tri_iff (a b c : Prog) (x y : Tree) :
    RunC okc all (.tri a b c) x y ↔ RunC okc all (tlIfLeaf a (.tri elFail b c)) x y := by
  rw [tlIfLeaf_iff]
  constructor
  · intro h
    cases h with
    | triL h => exact ⟨_, _, _, _, rfl, rfl, .inl ⟨rfl, rfl, h⟩⟩
    | triS h =>
      exact ⟨_, _, _, _, rfl, rfl, .inr ⟨(fun e => by cases e), (fun e => by cases e), .triS h⟩⟩
    | triF h =>
      exact ⟨_, _, _, _, rfl, rfl, .inr ⟨(fun e => by cases e), (fun e => by cases e), .triF h⟩⟩
  · rintro ⟨t, r, t', r', rfl, rfl, ⟨rfl, rfl, h⟩ | ⟨ht, _, h⟩⟩
    · exact .triL h
    · cases h with
      | triL _ => exact absurd rfl ht
      | triS h => exact .triS h
      | triF h => exact .triF h

/-- The conditional stem: `(△, r) ↦ (△, r)` and `(t, r) ↦ (t, △r)` for `t ≠ △`. -/
def tlCondStem : Prog := tlIfLeaf idP (.on idP (.atom .stem))

theorem tlCondStem_iff (x y : Tree) :
    RunC okc all tlCondStem x y ↔ ∃ t r, x = fork t r ∧
      ((t = leaf ∧ y = fork t r) ∨ (t ≠ leaf ∧ y = fork t (stem r))) := by
  rw [tlCondStem, tlIfLeaf_iff]
  constructor
  · rintro ⟨t, r, t', r', rfl, rfl, ⟨rfl, rfl, h⟩ | ⟨ht, _, h⟩⟩
    · exact ⟨leaf, r, rfl, .inl ⟨rfl, tl_idP h⟩⟩
    · cases h with
      | onF h1 h2 => cases tl_idP h1; cases h2; exact ⟨t, r, rfl, .inr ⟨ht, rfl⟩⟩
  · rintro ⟨t, r, rfl, ⟨rfl, rfl⟩ | ⟨ht, rfl⟩⟩
    · exact ⟨leaf, r, leaf, r, rfl, rfl, .inl ⟨rfl, rfl, fragIdR _⟩⟩
    · exact ⟨t, r, t, stem r, rfl, rfl, .inr ⟨ht, ht, .onF (fragIdR _) (.stem _ rfl)⟩⟩

/-- A second test loop body, `(u, (v, w)) ↦ (v, (△u, S w))`: from `(△, (v, w))` it
puts `v` itself on the left, so the loop stops at once exactly when `v = △△`. -/
def tlB2 (S : Prog) : Prog :=
  .seq xchg (.seq (.on idP (.on (.atom .stem) idP)) (.on idP (.on idP S)))

theorem tlB2_run {S : Prog} {w w' : Tree} (u v : Tree) (hS : RunC okc all S w w') :
    RunC okc all (tlB2 S) (fork u (fork v w)) (fork v (fork (stem u) w')) :=
  .seq ((tl_xchg_iff _ _).2 ⟨_, _, _, rfl, rfl⟩)
    (.seq (.onF (fragIdR _) (.onF (.stem _ rfl) (fragIdR _))) (.onF (fragIdR _) (.onF (fragIdR _) hS)))

/-- A program without `tri` or `eval`: swap the right part if the left part is
`△△`, swap it twice if the left part is neither `△` nor `△△`. -/
def tlWit : Prog :=
  .seq (.atom .unit) (.seq (.loop false (tlB2 (.atom .swap)))
    (.seq (Prog.loop false (tlB2 idP)).rev (.atom .unitInv)))

theorem tlWit_run :
    RunC okc all tlWit (fork (stem leaf) tlR0) (fork (stem leaf) tlR1) ∧
      RunC okc all tlWit (fork (fork leaf leaf) tlR0) (fork (fork leaf leaf) tlR0) := by
  constructor
  · have l1 : RunC okc all (.loop false (tlB2 (.atom .swap))) (fork leaf (fork (stem leaf) tlR0))
        (fork (stem leaf) (fork (stem leaf) tlR1)) :=
      .loop rfl (.done (tlB2_run _ _ (.swap _ _ rfl)) rfl)
    have l2 : RunC okc all (.loop false (tlB2 idP)) (fork leaf (fork (stem leaf) tlR1))
        (fork (stem leaf) (fork (stem leaf) tlR1)) :=
      .loop rfl (.done (tlB2_run _ _ (fragIdR _)) rfl)
    exact .seq (.unit _ rfl) (.seq l1 (.seq ((elC_rev_iff all_rev).2 l2) (.unitInv _ rfl)))
  · have l1 : RunC okc all (.loop false (tlB2 (.atom .swap)))
        (fork leaf (fork (fork leaf leaf) tlR0))
        (fork (stem leaf) (fork (stem (fork leaf leaf)) tlR0)) :=
      .loop rfl (.step (tlB2_run leaf (fork leaf leaf) (.swap _ _ rfl))
        (by simp [Tagged, endTag]) (by simp [Tagged, startTag])
        (.done (tlB2_run (fork leaf leaf) (stem leaf) (.swap _ _ rfl)) rfl))
    have l2 : RunC okc all (.loop false (tlB2 idP)) (fork leaf (fork (fork leaf leaf) tlR0))
        (fork (stem leaf) (fork (stem (fork leaf leaf)) tlR0)) :=
      .loop rfl (.step (tlB2_run leaf (fork leaf leaf) (fragIdR _))
        (by simp [Tagged, endTag]) (by simp [Tagged, startTag])
        (.done (tlB2_run (fork leaf leaf) (stem leaf) (fragIdR _)) rfl))
    exact .seq (.unit _ rfl) (.seq l1 (.seq ((elC_rev_iff all_rev).2 l2) (.unitInv _ rfl)))

end Pos2

/-! ### In fragments -/

/-- Runs in the full fragment of a program without `eval` are runs in every
fragment that allows its atoms and constructors. -/
theorem tl_restrict {okc : Con → Bool} {ok : Atom → Bool} (he : ok .eval = false) {P : Prog}
    {x y : Tree} (h : RunC okc all P x y) : P.allowedC okc ok = true → RunC okc ok P x y := by
  induction h using RunC.rec (motive_2 := fun d a x z _ =>
      a.allowedC okc ok = true → IterC okc ok d a x z) with
  | swap u v _ => intro hP; exact .swap u v hP
  | assoc u v w _ => intro hP; exact .assoc u v w hP
  | assocInv u v w _ => intro hP; exact .assocInv u v w hP
  | stem x _ => intro hP; exact .stem x hP
  | stemInv x _ => intro hP; exact .stemInv x hP
  | unit x _ => intro hP; exact .unit x hP
  | unitInv x _ => intro hP; exact .unitInv x hP
  | eval => intro hP; simp [Prog.allowedC, he] at hP
  | seq _ _ ih ih' =>
    intro hP; simp only [Prog.allowedC, Bool.and_eq_true] at hP
    exact .seq (ih hP.1.2) (ih' hP.2)
  | triL _ ih =>
    intro hP; simp only [Prog.allowedC, Bool.and_eq_true] at hP; exact .triL (ih hP.1.1.2)
  | triS _ ih =>
    intro hP; simp only [Prog.allowedC, Bool.and_eq_true] at hP; exact .triS (ih hP.1.2)
  | triF _ ih =>
    intro hP; simp only [Prog.allowedC, Bool.and_eq_true] at hP; exact .triF (ih hP.2)
  | onL => intro _; exact .onL
  | onS _ ih =>
    intro hP; simp only [Prog.allowedC, Bool.and_eq_true] at hP; exact .onS (ih hP.1.2)
  | onF _ _ ih ih' =>
    intro hP; simp only [Prog.allowedC, Bool.and_eq_true] at hP
    exact .onF (ih hP.1.2) (ih' hP.2)
  | loop hx _ ih =>
    intro hP; simp only [Prog.allowedC, Bool.and_eq_true] at hP; exact .loop hx (ih hP.2)
  | done _ ht ih => rename_i hP; exact .done (ih hP) ht
  | step _ hn hs _ ih ih' => rename_i hP; exact .step (ih hP) hn hs (ih' hP)

/-- `seq`, `on` and `loop` are allowed. -/
structure TlFrag (okc : Con → Bool) : Prop where
  seq : okc .seq = true
  on : okc .on = true
  loop : okc .loop = true

/-- Every constructor except `tri`. -/
def fragNoTri : Con → Bool
  | .tri => false
  | _ => true

theorem tlFrag_noTri : TlFrag fragNoTri := ⟨rfl, rfl, rfl⟩

section Allowed
variable {okc : Con → Bool} {ok : Atom → Bool}

theorem tl_hrev (hok : ∀ a, a ≠ .eval → ok a = true) : ∀ a, ok a.rev = ok a := by
  intro a
  cases a <;> simp only [Atom.rev] <;>
    first | rfl | rw [hok _ (by decide), hok _ (by decide)]

theorem tl_allowedC_pushConst (hf : TlFrag okc) (hok : ∀ a, a ≠ .eval → ok a = true)
    (C : Tree) : (pushConst C).allowedC okc ok = true := by
  have h1 := hok .unit (by decide)
  have h2 := hok .stem (by decide)
  have h3 := hok .stemInv (by decide)
  have h4 := hok .assocInv (by decide)
  induction C <;> simp [pushConst, Prog.allowedC, idP, hf.seq, hf.on, *]

theorem tlIfLeaf_allowedC (hf : TlFrag okc) (hok : ∀ a, a ≠ .eval → ok a = true) {a b : Prog}
    (ha : a.allowedC okc ok = true) (hb : b.allowedC okc ok = true) :
    (tlIfLeaf a b).allowedC okc ok = true := by
  have hrev := tl_hrev hok
  have h1 := hok .swap (by decide)
  have h2 := hok .assoc (by decide)
  have h3 := hok .assocInv (by decide)
  have h4 := hok .stem (by decide)
  have h5 := hok .stemInv (by decide)
  have h6 := hok .unit (by decide)
  have h7 := hok .unitInv (by decide)
  have hp := tl_allowedC_pushConst hf hok (fork (stem leaf) leaf)
  have hL : ∀ S : Prog, S.allowedC okc ok = true → (tlCtl S).allowedC okc ok = true := by
    intro S hS
    simp [tlCtl, tlL, tlB, xchg, idP, Prog.allowedC, hf.seq, hf.on, hf.loop,
      allowedC_rev hrev, *]
  have hc := hL tlSw (by simp [tlSw, idP, Prog.allowedC, hf.on, hf.seq, *])
  have hphi : tlPhi.allowedC okc ok = true := by
    simp [tlPhi, tlTuck, tlSw, xchg, idP, Prog.allowedC, hf.seq, hf.on, *]
  have hd1 : tlD1.allowedC okc ok = true := by
    simp [tlD1, idP, Prog.allowedC, hf.seq, hf.on, *]
  simp only [tlIfLeaf, tlDisp, tlD3, Prog.allowedC, hf.seq, hf.on, allowedC_rev hrev, hphi, hd1,
    hc, ha, hb, idP, h4, h5, Bool.and_true]

theorem tlCondStem_allowedC (hf : TlFrag okc) (hok : ∀ a, a ≠ .eval → ok a = true) :
    tlCondStem.allowedC okc ok = true :=
  tlIfLeaf_allowedC hf hok (by simp [idP, Prog.allowedC, hf.seq, hok]) (by
    simp [idP, Prog.allowedC, hf.on, hf.seq, hok])

theorem tlWit_allowedC (hf : TlFrag okc) (hok : ∀ a, a ≠ .eval → ok a = true) :
    tlWit.allowedC okc ok = true := by
  have hrev := tl_hrev hok
  simp [tlWit, tlB2, xchg, idP, Prog.allowedC, hf.seq, hf.on, hf.loop, hok, allowedC_rev hrev]

end Allowed

section Frag
variable {okc : Con → Bool} {ok : Atom → Bool}

/-- For a program without `eval`, runs in `ok` are runs in `all`. -/
theorem tl_runC_iff_all (he : ok .eval = false) {P : Prog} (hP : P.allowedC okc ok = true)
    {x y : Tree} : RunC okc ok P x y ↔ RunC okc all P x y :=
  ⟨fun h => runC_of_run_noEval okc (fun _ _ => rfl) he h.toRun, fun h => tl_restrict he h hP⟩

/-- **The leaf branch without `tri`**, in a fragment: with `seq`, `on`, `loop` and
the seven atoms other than `eval`, `tlIfLeaf a b` runs `a` on a leaf left part and
`b` on any other, with the matching exit assertion. If the fragment has no `tri`,
neither has `tlIfLeaf a b` (given `a` and `b` in the fragment). -/
theorem tlIfLeaf_iff_frag (hf : TlFrag okc) (hok : ∀ a, a ≠ .eval → ok a = true)
    (he : ok .eval = false) {a b : Prog} (ha : a.allowedC okc ok = true)
    (hb : b.allowedC okc ok = true) (x y : Tree) :
    RunC okc ok (tlIfLeaf a b) x y ↔ ∃ t r t' r', x = fork t r ∧ y = fork t' r' ∧
      ((t = leaf ∧ t' = leaf ∧ RunC okc ok a x y) ∨
       (t ≠ leaf ∧ t' ≠ leaf ∧ RunC okc ok b x y)) := by
  rw [tl_runC_iff_all he (tlIfLeaf_allowedC hf hok ha hb), tlIfLeaf_iff,
    tl_runC_iff_all he ha, tl_runC_iff_all he hb]

/-- **The conditional stem, without `tri`**: `(△, r) ↦ (△, r)` and
`(△△, r) ↦ (△△, △r)` for every `r`, in every fragment with `seq`, `on`, `loop`
and the seven atoms other than `eval` (so in `fragNoTri`). -/
theorem tlCondStem_frag (hf : TlFrag okc) (hok : ∀ a, a ≠ .eval → ok a = true)
    (he : ok .eval = false) (r : Tree) :
    RunC okc ok tlCondStem (fork leaf r) (fork leaf r) ∧
      RunC okc ok tlCondStem (fork (stem leaf) r) (fork (stem leaf) (stem r)) := by
  rw [tl_runC_iff_all he (tlCondStem_allowedC hf hok), tl_runC_iff_all he (tlCondStem_allowedC hf hok),
    tlCondStem_iff, tlCondStem_iff]
  exact ⟨⟨leaf, r, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨stem leaf, r, rfl, .inr ⟨(fun e => by cases e), rfl⟩⟩⟩

/-- **`tri_necessary_without_loop` needs its `hloop`.** With `loop`, a program
without `tri` and `eval` does what that theorem rules out without `loop`: swap the
right part when the left part is `△△` and keep it when the left part is `(△, △)`. -/
theorem tri_without_loop_witness (hf : TlFrag okc) (hok : ∀ a, a ≠ .eval → ok a = true)
    (he : ok .eval = false) :
    ∃ P : Prog, P.allowedC okc ok = true ∧
      RunC okc ok P (fork (stem leaf) (fork leaf (stem leaf)))
          (fork (stem leaf) (fork (stem leaf) leaf)) ∧
        RunC okc ok P (fork (fork leaf leaf) (fork leaf (stem leaf)))
          (fork (fork leaf leaf) (fork leaf (stem leaf))) :=
  ⟨tlWit, tlWit_allowedC hf hok, tl_restrict he tlWit_run.1 (tlWit_allowedC hf hok),
    tl_restrict he tlWit_run.2 (tlWit_allowedC hf hok)⟩

end Frag

end RevCore
end TreeCalculus

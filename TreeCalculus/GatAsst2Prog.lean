/-
# The assistant completed, V: the whole decision for open terms as a tree

Round 7 compiled only the *evaluation* half of the normalizer
(`GatAsstProg`), so its trees decided closed boolean equations; normal forms
of open terms were computed in Lean. Here the whole normalizer for open terms
of the simply typed fragment, evaluation *and* read-back, is a first-order
program (`Tree.FO`) compiled by `fxCompile` into closed trees:

  `Eval gjaNormT (⌜Γ⌝, ⌜A⌝, ⌜t⌝) r ↔ r = ⌜gjaLvNf (gjaStd Γ) |Γ| (gjNorm t)⌝`   (`gjaNormT_spec'`)
  `Eval gjaDecT (⌜Γ⌝, ⌜A⌝, ⌜t⌝, ⌜u⌝) tt ↔ Derivable TT.pres (⟦Γ⟧ ⊢ ⟦t⟧ = ⟦u⟧ : ⟦A⟧)`   (`gjaDecT_iff`)

that is, the normal form tree computes round 7's normal form `gjNorm t`
(written with de Bruijn levels, an injective writing, `GatAsst2Rel`), and the
decision tree decides derivability in `TT.pres` of every equation between
open fragment terms, at every type, with no "unknown" (by the conservativity
of `GatAsst2Conserv`).

**The program** `gjaProg` is untyped normalization by evaluation with
closures and de Bruijn levels. Values are booleans (`△` false, `△△` true,
`△ △ n` a neutral boolean), closures `△ △ (env, body)`, reflected neutral
functions `△ (△△) ((⌜A⌝, ⌜B⌝), n)`, and pairs `△ a b`. Neutral terms are kept
with the values they are applied to and the types to read those back at
(`app n ⌜A⌝ a`, `ite n ⌜A⌝ x y`), and read back only when the level is known.
Functions: `gjaEvalF` (evaluation; `if` on a neutral reflects a neutral `if`),
`gjaLookF`, `gjaApplyF` (a closure, or a reflected neutral), `gjaReflectF`
and `gjaReifyF` (type-directed, at a level `k`: a function is applied to the
reflected variable `k` and read back under `λ⌜A⌝`), `gjaReadNeF`, `gjaGenF`
(the environment of reflected variables of a context, and its length),
`gjaNormF`, `gjaEqF` (equality of trees) and `gjaDecF`. Terms are coded with
the result type of `if` (`gjaTmCode`); types by the codes of their raw names
(`gjaTyCode`); raw terms by `gjaRCode`, which is injective (`gjaRCode_inj`, by
a decoder).

**Correctness** is a Tait-style relation `GjaCV` between the trees the program
returns and the values of the normalizing model (`gjaTy A`): at `Bool` the
boolean, or a neutral tree `n` whose read-back at every level `k` is the code
of `r k` (`GjaNeR`); at `A ⇒ B`, applying to a related argument terminates
with a related result; at `A × B`, pairs. Reflection and reification are
related (`gjaRRT_all`), evaluation in related environments terminates with a
related value (`gjaFundT`), the generic environment is related
(`gjaGen_run`), so the program computes `gjaNorm t` (`gjaNorm_run`), which
`GatAsst2Rel` identifies with `gjNorm t`.

* `gjaRCode`, `gjaRDec`, `gjaRCode_inj`, `gjaTyCode`, `gjaCxCode`, `gjaTmCode`   codes
* `gjaEvalF` … `gjaDecF`, **`gjaProg`**, `gjaProg_wf`
* `GjaNeR`, **`GjaCV`**, `GjaCEnv`, **`gjaRRT_all`**, `gjaLook_run`, **`gjaFundT`**, `gjaGen_run`
* **`gjaNorm_run`**, `gjaEq_run`, `gjaDec_run`
* `gjaNormT`, `gjaDecT`, **`gjaNormT_spec`**, **`gjaNormT_spec'`**, **`gjaDecT_iff`**, `gjaDecT_ff_iff`

Not proved here. Nothing about inputs that are not codes of well-typed terms
(the program may loop or return junk on them). The cost of the trees is not
bounded. Dependent types are not normalized: the fragment is the simply typed
one. The certificates (derivations that `check` accepts) are still produced by
a Lean function (`gjEqCert`), not by a tree; the tree decides, it does not
certify.
-/
import TreeCalculus.GatAsst2Conserv
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

/-! ## Codes -/

/-- **Raw terms as trees**: a numeral tag and a payload; type names `tyB = △`,
`tyPi a b = △ (a, b)`, `tySg a b = (9, (a, b))`. -/
def gjaRCode : GjaR → Tree
  | .var l => .fork (Tree.num 0) (Tree.num l)
  | .app f a => .fork (Tree.num 1) (.fork (gjaRCode f) (gjaRCode a))
  | .fst p => .fork (Tree.num 2) (gjaRCode p)
  | .snd p => .fork (Tree.num 3) (gjaRCode p)
  | .ite b x y => .fork (Tree.num 4) (.fork (gjaRCode b) (.fork (gjaRCode x) (gjaRCode y)))
  | .lam a t => .fork (Tree.num 5) (.fork (gjaRCode a) (gjaRCode t))
  | .pair x y => .fork (Tree.num 6) (.fork (gjaRCode x) (gjaRCode y))
  | .tt => .fork (Tree.num 7) .leaf
  | .ff => .fork (Tree.num 8) .leaf
  | .tyB => .leaf
  | .tyPi a b => .stem (.fork (gjaRCode a) (gjaRCode b))
  | .tySg a b => .fork (Tree.num 9) (.fork (gjaRCode a) (gjaRCode b))
  | .junk => .fork (Tree.num 10) .leaf

def gjaNumDec : Tree → Option Nat
  | .leaf => some 0
  | .stem t => (gjaNumDec t).map (· + 1)
  | .fork _ _ => none

theorem gjaNumDec_num : ∀ n : Nat, gjaNumDec (Tree.num n) = some n
  | 0 => rfl
  | n + 1 => by simp only [Tree.num, gjaNumDec, gjaNumDec_num n, Option.map_some]

/-- A decoder of raw terms, a left inverse of `gjaRCode`. -/
def gjaRDec : Tree → Option GjaR
  | .leaf => some .tyB
  | .stem (.fork a b) => do pure (.tyPi (← gjaRDec a) (← gjaRDec b))
  | .stem _ => none
  | .fork t p =>
    match gjaNumDec t, p with
    | some 0, p => (gjaNumDec p).map GjaR.var
    | some 1, .fork f a => do pure (.app (← gjaRDec f) (← gjaRDec a))
    | some 2, p => (gjaRDec p).map GjaR.fst
    | some 3, p => (gjaRDec p).map GjaR.snd
    | some 4, .fork b (.fork x y) => do pure (.ite (← gjaRDec b) (← gjaRDec x) (← gjaRDec y))
    | some 5, .fork a t => do pure (.lam (← gjaRDec a) (← gjaRDec t))
    | some 6, .fork x y => do pure (.pair (← gjaRDec x) (← gjaRDec y))
    | some 7, _ => some .tt
    | some 8, _ => some .ff
    | some 9, .fork a b => do pure (.tySg (← gjaRDec a) (← gjaRDec b))
    | some 10, _ => some .junk
    | _, _ => none

theorem gjaRDec_code : ∀ a : GjaR, gjaRDec (gjaRCode a) = some a
  | .var l => by simp [gjaRCode, gjaRDec, gjaNumDec_num]
  | .app f a => by simp [gjaRCode, gjaRDec, gjaNumDec_num, gjaRDec_code f, gjaRDec_code a]
  | .fst p => by simp [gjaRCode, gjaRDec, gjaNumDec_num, gjaRDec_code p]
  | .snd p => by simp [gjaRCode, gjaRDec, gjaNumDec_num, gjaRDec_code p]
  | .ite b x y => by
    simp [gjaRCode, gjaRDec, gjaNumDec_num, gjaRDec_code b, gjaRDec_code x, gjaRDec_code y]
  | .lam a t => by simp [gjaRCode, gjaRDec, gjaNumDec_num, gjaRDec_code a, gjaRDec_code t]
  | .pair x y => by simp [gjaRCode, gjaRDec, gjaNumDec_num, gjaRDec_code x, gjaRDec_code y]
  | .tt => by simp [gjaRCode, gjaRDec, gjaNumDec_num]
  | .ff => by simp [gjaRCode, gjaRDec, gjaNumDec_num]
  | .tyB => rfl
  | .tyPi a b => by simp [gjaRCode, gjaRDec, gjaRDec_code a, gjaRDec_code b]
  | .tySg a b => by simp [gjaRCode, gjaRDec, gjaNumDec_num, gjaRDec_code a, gjaRDec_code b]
  | .junk => by simp [gjaRCode, gjaRDec, gjaNumDec_num]

/-- **The coding of raw terms is injective.** -/
theorem gjaRCode_inj {a b : GjaR} (h : gjaRCode a = gjaRCode b) : a = b := by
  have h1 := gjaRDec_code a
  rw [h, gjaRDec_code b] at h1
  exact (Option.some.inj h1).symm

/-- A simple type, coded by its raw name. -/
def gjaTyCode (A : GnTy) : Tree := gjaRCode (gjaTy A).name

theorem gjaTyCode_bool : gjaTyCode .bool = .leaf := rfl
theorem gjaTyCode_arr (A B : GnTy) :
    gjaTyCode (.arr A B) = .stem (.fork (gjaTyCode A) (gjaTyCode B)) := rfl
theorem gjaTyCode_prod (A B : GnTy) :
    gjaTyCode (.prod A B) = .fork (Tree.num 9) (.fork (gjaTyCode A) (gjaTyCode B)) := rfl

/-- A context: the list of the codes of its types, the most recent first. -/
def gjaCxCode : List GnTy → Tree
  | [] => .leaf
  | A :: Γ => .fork (gjaTyCode A) (gjaCxCode Γ)

/-- **A term**, with the result type of each `if`. -/
def gjaTmCode : {Γ : List GnTy} → {A : GnTy} → GnTm Γ A → Tree
  | _, _, .var x => .fork .leaf (Tree.num (gjVarIdx x))
  | _, _, .lam t => .fork (Tree.num 1) (gjaTmCode t)
  | _, _, .app t u => .fork (Tree.num 2) (.fork (gjaTmCode t) (gjaTmCode u))
  | _, _, .pair x y => .fork (Tree.num 3) (.fork (gjaTmCode x) (gjaTmCode y))
  | _, _, .fst t => .fork (Tree.num 4) (gjaTmCode t)
  | _, _, .snd t => .fork (Tree.num 5) (gjaTmCode t)
  | _, _, .tt => .fork (Tree.num 6) .leaf
  | _, _, .ff => .fork (Tree.num 7) .leaf
  | _, _, @GnTm.ite _ A b x y =>
    .fork (Tree.num 8) (.fork (gjaTyCode A) (.fork (gjaTmCode b) (.fork (gjaTmCode x) (gjaTmCode y))))

/-! ## The program

Generated with de Bruijn indices: a `case` on `fork u v` binds `v` as `var 0`
and `u` as `var 1` above the enclosing variables, on `stem u` binds `u` as
`var 0`. -/

/-- Function 0: **evaluation**. Argument `(env, ⌜t⌝)`. `if` on a neutral boolean `n`
reflects the neutral `ite n ⌜A⌝ x y` at the annotated type `A`. -/
def gjaEvalF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.call 1 (.fork (.var 0) (.var 3))) (.case (.var 0) (.fork .leaf (.fork (.var 4) (.var 1))) (.case (.var 0) (.case (.var 2) .leaf .leaf (.call 2 (.fork (.call 0 (.fork (.var 7) (.var 1))) (.call 0 (.fork (.var 7) (.var 0)))))) (.case (.var 0) (.case (.var 3) .leaf .leaf (.fork (.call 0 (.fork (.var 8) (.var 1))) (.call 0 (.fork (.var 8) (.var 0))))) (.case (.var 0) (.case (.call 0 (.fork (.var 7) (.var 4))) .leaf .leaf (.var 1)) (.case (.var 0) (.case (.call 0 (.fork (.var 8) (.var 5))) .leaf .leaf (.var 0)) (.case (.var 0) (.stem .leaf) (.case (.var 0) .leaf (.case (.var 0) (.case (.var 8) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 17) (.var 3))) (.call 0 (.fork (.var 17) (.var 0))) (.call 0 (.fork (.var 18) (.var 2))) (.call 3 (.fork (.var 7) (.fork (.stem (.stem (.stem (.stem .leaf)))) (.fork (.var 0) (.fork (.var 7) (.fork (.call 0 (.fork (.var 19) (.var 3))) (.call 0 (.fork (.var 19) (.var 2))))))))))))) .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))

/-- Function 1: lookup. Argument `(num i, env)`. -/
def gjaLookF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.var 1)) (.case (.var 1) .leaf .leaf (.call 1 (.fork (.var 2) (.var 0)))) .leaf))

/-- Function 2: application of a closure `△ △ (env, body)` or of a reflected neutral
`△ (△△) ((⌜A⌝, ⌜B⌝), n)` to a value. -/
def gjaApplyF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.call 0 (.fork (.fork (.var 4) (.var 1)) (.var 0)))) (.case (.var 1) .leaf .leaf (.case (.var 1) .leaf .leaf (.call 3 (.fork (.var 0) (.fork (.stem .leaf) (.fork (.var 2) (.fork (.var 1) (.var 7)))))))) .leaf)))

/-- Function 3: **reflection** of a neutral at a type. Argument `(⌜A⌝, n)`. -/
def gjaReflectF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.fork .leaf (.var 0)) (.fork (.stem .leaf) (.fork (.var 0) (.var 1))) (.case (.var 0) .leaf .leaf (.fork (.call 3 (.fork (.var 1) (.fork (.stem (.stem .leaf)) (.var 4)))) (.call 3 (.fork (.var 0) (.fork (.stem (.stem (.stem .leaf))) (.var 4))))))))

/-- Function 4: **reification** at a type and a level. Argument `(⌜A⌝, (num k, v))`. -/
def gjaReifyF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 3) (.case (.var 0) (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) .leaf) (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) .leaf) (.call 5 (.fork (.var 3) (.var 0)))) (.case (.var 0) .leaf .leaf (.fork (.stem (.stem (.stem (.stem (.stem .leaf))))) (.fork (.var 1) (.call 4 (.fork (.var 0) (.fork (.stem (.var 4)) (.call 2 (.fork (.var 3) (.call 3 (.fork (.var 1) (.fork .leaf (.var 4)))))))))))) (.case (.var 0) .leaf .leaf (.case (.var 4) .leaf .leaf (.fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork (.call 4 (.fork (.var 3) (.fork (.var 7) (.var 1)))) (.call 4 (.fork (.var 2) (.fork (.var 7) (.var 0)))))))))))

/-- Function 5: read-back of a neutral at a level. Argument `(num k, n)`. -/
def gjaReadNeF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.fork .leaf (.var 0)) (.case (.var 0) (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.stem .leaf) (.fork (.call 5 (.fork (.var 8) (.var 3))) (.call 4 (.fork (.var 1) (.fork (.var 8) (.var 0)))))))) (.case (.var 0) (.fork (.stem (.stem .leaf)) (.call 5 (.fork (.var 5) (.var 2)))) (.case (.var 0) (.fork (.stem (.stem (.stem .leaf))) (.call 5 (.fork (.var 6) (.var 3)))) (.case (.var 0) (.case (.var 4) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.stem (.stem (.stem (.stem .leaf)))) (.fork (.call 5 (.fork (.var 13) (.var 5))) (.fork (.call 4 (.fork (.var 3) (.fork (.var 13) (.var 1)))) (.call 4 (.fork (.var 3) (.fork (.var 13) (.var 0)))))))))) .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))

/-- Function 6: the environment of reflected variables of a context, with its length. -/
def gjaGenF : Tree.FO :=
  (.case (.var 0) (.fork .leaf .leaf) .leaf (.case (.call 6 (.var 0)) .leaf .leaf (.fork (.fork (.call 3 (.fork (.var 3) (.fork .leaf (.var 0)))) (.var 1)) (.stem (.var 0)))))

/-- Function 7: **the normal form**. Argument `(⌜Γ⌝, (⌜A⌝, ⌜t⌝))`. -/
def gjaNormF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 6 (.var 3)) .leaf .leaf (.call 4 (.fork (.var 3) (.fork (.var 0) (.call 0 (.fork (.var 1) (.var 2)))))))))

/-- Function 8: equality of trees (as `gtEqF`). -/
def gjaEqF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf)
      (.case (.var 1) .leaf (.call 8 (.fork (.var 1) (.var 0))) .leaf)
      (.case (.var 2)
        .leaf
        .leaf
        (.case (.call 8 (.fork (.var 3) (.var 1)))
          .leaf
          (.call 8 (.fork (.var 3) (.var 1)))
          .leaf))))

/-- Function 9: **the decision**: normalize both terms, compare. -/
def gjaDecF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 8 (.fork (.call 7 (.fork (.var 5) (.fork (.var 3) (.var 1)))) (.call 7 (.fork (.var 5) (.fork (.var 3) (.var 0)))))))))

/-- **The program.** -/
def gjaProg : List Tree.FO :=
  [gjaEvalF, gjaLookF, gjaApplyF, gjaReflectF, gjaReifyF, gjaReadNeF, gjaGenF, gjaNormF, gjaEqF, gjaDecF]

theorem gjaProg_wf : Tree.WFP gjaProg := by
  intro f body h
  have hall : gjaProg.all (fun b => gtWfeB gjaProg.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

/-! ## The relation -/

/-- A neutral tree whose read-back at every level `k` is the code of `r k`. -/
def GjaNeR (n : Tree) (r : Nat → GjaR) : Prop :=
  ∀ k, Tree.Run gjaProg [.fork (Tree.num k) n] gjaReadNeF (gjaRCode (r k))

/-- The relation at `Bool`. -/
@[reducible] def GjaCVB (v : Tree) : GjaB → Prop
  | .tt => v = .stem .leaf
  | .ff => v = .leaf
  | .ne r => ∃ n, v = .fork .leaf n ∧ GjaNeR n r

/-- **Trees related to values of the normalizing model.** -/
@[reducible] def GjaCV : (A : GnTy) → Tree → (gjaTy A).T → Prop
  | .bool, v, w => GjaCVB v w
  | .arr A B, f, g => ∀ (a : Tree) (x : (gjaTy A).T), GjaCV A a x →
      ∃ r, Tree.Run gjaProg [.fork f a] gjaApplyF r ∧ GjaCV B r (g x)
  | .prod A B, p, q => ∃ a b, p = .fork a b ∧ GjaCV A a (Sigma.fst q) ∧ GjaCV B b (Sigma.snd q)

/-- Reflection gives related trees; related trees read back to the codes of the
model's reification, at every level. -/
def GjaRRT (A : GnTy) : Prop :=
  (∀ (n : Tree) (r : Nat → GjaR), GjaNeR n r →
     ∃ v, Tree.Run gjaProg [.fork (gjaTyCode A) n] gjaReflectF v ∧ GjaCV A v ((gjaTy A).refl r)) ∧
  (∀ (v : Tree) (w : (gjaTy A).T), GjaCV A v w → ∀ k,
     Tree.Run gjaProg [.fork (gjaTyCode A) (.fork (Tree.num k) v)] gjaReifyF
       (gjaRCode ((gjaTy A).reify w k)))

/-- The neutral variable at level `k` reads back as itself. -/
theorem gjaVarNe (l : Nat) : GjaNeR (.fork .leaf (Tree.num l)) (fun _ => .var l) := by
  intro k
  unfold gjaReadNeF
  repeat gt_step

/-- **Reflection and reification, in the program.** -/
theorem gjaRRT_all : ∀ A : GnTy, GjaRRT A
  | .bool => by
    refine ⟨?_, ?_⟩
    · intro n r hn
      refine ⟨.fork .leaf n, ?_, n, rfl, hn⟩
      unfold gjaReflectF
      rw [gjaTyCode_bool]
      repeat gt_step
    · intro v w h k
      cases w with
      | tt =>
        have hv : v = .stem .leaf := h
        subst hv
        unfold gjaReifyF
        rw [gjaTyCode_bool]
        repeat gt_step
      | ff =>
        have hv : v = .leaf := h
        subst hv
        unfold gjaReifyF
        rw [gjaTyCode_bool]
        repeat gt_step
      | ne r =>
        obtain ⟨n, hv, hn⟩ := h
        subst hv
        have h1 := hn k
        unfold gjaReifyF
        rw [gjaTyCode_bool]
        repeat gt_step
  | .arr A B => by
    obtain ⟨rA, iA⟩ := gjaRRT_all A
    obtain ⟨rB, iB⟩ := gjaRRT_all B
    refine ⟨?_, ?_⟩
    · intro n r hn
      refine ⟨.fork (.stem .leaf) (.fork (.fork (gjaTyCode A) (gjaTyCode B)) n), ?_, ?_⟩
      · unfold gjaReflectF
        rw [gjaTyCode_arr]
        repeat gt_step
      · intro a x ha
        have hn' : GjaNeR (.fork (Tree.num 1) (.fork n (.fork (gjaTyCode A) a)))
            (fun k => .app (r k) ((gjaTy A).reify x k)) := by
          intro k
          have h1 := hn k
          have h2 := iA a x ha k
          unfold gjaReadNeF
          repeat gt_step
        obtain ⟨v, hv, cv⟩ := rB _ _ hn'
        refine ⟨v, ?_, cv⟩
        unfold gjaApplyF
        repeat gt_step
    · intro f g hf k
      obtain ⟨v0, hv0, cv0⟩ := rA _ _ (gjaVarNe k)
      obtain ⟨r1, hr1, cr1⟩ := hf v0 _ cv0
      have h3 := iB r1 _ cr1 (k + 1)
      unfold gjaReifyF
      rw [gjaTyCode_arr]
      repeat gt_step
  | .prod A B => by
    obtain ⟨rA, iA⟩ := gjaRRT_all A
    obtain ⟨rB, iB⟩ := gjaRRT_all B
    refine ⟨?_, ?_⟩
    · intro n r hn
      have hn1 : GjaNeR (.fork (Tree.num 2) n) (fun k => .fst (r k)) := by
        intro k
        have h1 := hn k
        unfold gjaReadNeF
        repeat gt_step
      have hn2 : GjaNeR (.fork (Tree.num 3) n) (fun k => .snd (r k)) := by
        intro k
        have h1 := hn k
        unfold gjaReadNeF
        repeat gt_step
      obtain ⟨v1, hv1, cv1⟩ := rA _ _ hn1
      obtain ⟨v2, hv2, cv2⟩ := rB _ _ hn2
      refine ⟨.fork v1 v2, ?_, v1, v2, rfl, cv1, cv2⟩
      unfold gjaReflectF
      rw [gjaTyCode_prod]
      repeat gt_step
    · intro p q h k
      obtain ⟨a, b, hp, ca, cb⟩ := h
      subst hp
      have h1 := iA a _ ca k
      have h2 := iB b _ cb k
      unfold gjaReifyF
      rw [gjaTyCode_prod]
      repeat gt_step

/-! ## Evaluation -/

/-- Environments of related trees, as fork-lists. -/
@[reducible] def GjaCEnv : (Γ : List GnTy) → Tree → gjaEnv Γ → Prop
  | [], e, _ => e = .leaf
  | A :: Γ, e, γ => ∃ v rest, e = .fork v rest ∧ GjaCV A v γ.2 ∧ GjaCEnv Γ rest γ.1

theorem gjaLook_run : ∀ {Γ : List GnTy} {A : GnTy} (x : GnVar Γ A) (e : Tree) (γ : gjaEnv Γ),
    GjaCEnv Γ e γ →
    ∃ v, Tree.Run gjaProg [.fork (Tree.num (gjVarIdx x)) e] gjaLookF v ∧ GjaCV A v (gjaLook x γ)
  | _, _, .zero, _, _, h => by
    obtain ⟨v, rest, rfl, hv, _⟩ := h
    exact ⟨v, by unfold gjaLookF; repeat gt_step, hv⟩
  | _, _, .succ x, _, _, h => by
    obtain ⟨v, rest, rfl, _, hr⟩ := h
    obtain ⟨w, hw, cw⟩ := gjaLook_run x rest _ hr
    exact ⟨w, by unfold gjaLookF; repeat gt_step, cw⟩

/-- **The fundamental lemma**: evaluating a term in a related environment
terminates with a related value. -/
theorem gjaFundT : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) (e : Tree) (γ : gjaEnv Γ),
    GjaCEnv Γ e γ →
    ∃ r, Tree.Run gjaProg [.fork e (gjaTmCode t)] gjaEvalF r ∧ GjaCV A r (gjaEval t γ)
  | _, _, .var x, e, γ, h => by
    obtain ⟨v, hv, cv⟩ := gjaLook_run x e γ h
    exact ⟨v, by unfold gjaEvalF; repeat gt_step, cv⟩
  | _, _, @GnTm.lam _ A B t, e, γ, h => by
    refine ⟨.fork .leaf (.fork e (gjaTmCode t)), by unfold gjaEvalF; repeat gt_step, ?_⟩
    intro a x ha
    obtain ⟨r, hr, cr⟩ := gjaFundT t (.fork a e) ⟨γ, x⟩ ⟨a, e, rfl, ha, h⟩
    exact ⟨r, by unfold gjaApplyF; repeat gt_step, cr⟩
  | _, _, @GnTm.app _ A B t u, e, γ, h => by
    obtain ⟨rf, hf, cf⟩ := gjaFundT t e γ h
    obtain ⟨ru, hu, cu⟩ := gjaFundT u e γ h
    obtain ⟨r, hr, cr⟩ := cf ru (gjaEval u γ) cu
    exact ⟨r, by unfold gjaEvalF; repeat gt_step, cr⟩
  | _, _, @GnTm.pair _ A B x y, e, γ, h => by
    obtain ⟨rx, hx, cx⟩ := gjaFundT x e γ h
    obtain ⟨ry, hy, cy⟩ := gjaFundT y e γ h
    exact ⟨.fork rx ry, by unfold gjaEvalF; repeat gt_step, rx, ry, rfl, cx, cy⟩
  | _, _, @GnTm.fst _ A B t, e, γ, h => by
    obtain ⟨rt, ht, ct⟩ := gjaFundT t e γ h
    obtain ⟨a, b, hab, ca, _⟩ := ct
    subst hab
    exact ⟨a, by unfold gjaEvalF; repeat gt_step, ca⟩
  | _, _, @GnTm.snd _ A B t, e, γ, h => by
    obtain ⟨rt, ht, ct⟩ := gjaFundT t e γ h
    obtain ⟨a, b, hab, _, cb⟩ := ct
    subst hab
    exact ⟨b, by unfold gjaEvalF; repeat gt_step, cb⟩
  | _, _, .tt, e, γ, _ => ⟨.stem .leaf, by unfold gjaEvalF; repeat gt_step, rfl⟩
  | _, _, .ff, e, γ, _ => ⟨.leaf, by unfold gjaEvalF; repeat gt_step, rfl⟩
  | _, _, @GnTm.ite _ A b x y, e, γ, h => by
    obtain ⟨rb, hb, cb⟩ := gjaFundT b e γ h
    obtain ⟨rx, hx, cx⟩ := gjaFundT x e γ h
    obtain ⟨ry, hy, cy⟩ := gjaFundT y e γ h
    have hev : gjaEval (GnTm.ite b x y) γ =
        gjaIf (C := fun _ => gjaTy A) (gjaEval x γ) (gjaEval y γ) (gjaEval b γ) := rfl
    rw [hev]
    revert cb
    cases gjaEval b γ with
    | tt =>
      intro cb
      have cb' : rb = .stem .leaf := cb
      subst cb'
      exact ⟨rx, by unfold gjaEvalF; repeat gt_step, cx⟩
    | ff =>
      intro cb
      have cb' : rb = .leaf := cb
      subst cb'
      exact ⟨ry, by unfold gjaEvalF; repeat gt_step, cy⟩
    | ne r =>
      intro cb
      obtain ⟨n, hn0, hn⟩ := cb
      subst hn0
      have hn' : GjaNeR (.fork (Tree.num 4) (.fork n (.fork (gjaTyCode A) (.fork rx ry))))
          (fun k => .ite (r k) ((gjaTy A).reify (gjaEval x γ) k) ((gjaTy A).reify (gjaEval y γ) k)) := by
        intro k
        have h1 := hn k
        have h2 := (gjaRRT_all A).2 rx _ cx k
        have h3 := (gjaRRT_all A).2 ry _ cy k
        unfold gjaReadNeF
        repeat gt_step
      obtain ⟨v, hv, cv⟩ := (gjaRRT_all A).1 _ _ hn'
      exact ⟨v, by unfold gjaEvalF; repeat gt_step, cv⟩

/-- The environment of reflected variables, and the length of the context. -/
theorem gjaGen_run : ∀ Γ : List GnTy, ∃ e,
    Tree.Run gjaProg [gjaCxCode Γ] gjaGenF (.fork e (Tree.num Γ.length)) ∧ GjaCEnv Γ e (gjaGen Γ)
  | [] => ⟨.leaf, by unfold gjaGenF; repeat gt_step, rfl⟩
  | A :: Γ => by
    obtain ⟨e, he, ce⟩ := gjaGen_run Γ
    obtain ⟨v0, hv0, cv0⟩ := (gjaRRT_all A).1 _ _ (gjaVarNe Γ.length)
    refine ⟨.fork v0 e, ?_, v0, e, rfl, cv0, ce⟩
    unfold gjaGenF
    repeat gt_step

/-- **The program computes the model's normal form.** -/
theorem gjaNorm_run {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) :
    Tree.Run gjaProg [.fork (gjaCxCode Γ) (.fork (gjaTyCode A) (gjaTmCode t))] gjaNormF
      (gjaRCode (gjaNorm t)) := by
  obtain ⟨e, he, ce⟩ := gjaGen_run Γ
  obtain ⟨r, hr, cr⟩ := gjaFundT t e (gjaGen Γ) ce
  have hi := (gjaRRT_all A).2 r _ cr Γ.length
  unfold gjaNormF gjaNorm
  repeat gt_step

theorem gjaEq_run : ∀ a b : Tree, Tree.Run gjaProg [.fork a b] gjaEqF (gtBool (decide (a = b)))
  | .leaf, .leaf => by unfold gjaEqF; repeat gt_step
  | .leaf, .stem _ => by unfold gjaEqF; repeat gt_step
  | .leaf, .fork _ _ => by unfold gjaEqF; repeat gt_step
  | .stem _, .leaf => by unfold gjaEqF; repeat gt_step
  | .stem a, .stem b => by
    have ih := gjaEq_run a b
    simp only [Tree.stem.injEq]
    unfold gjaEqF
    repeat gt_step
  | .stem _, .fork _ _ => by unfold gjaEqF; repeat gt_step
  | .fork _ _, .leaf => by unfold gjaEqF; repeat gt_step
  | .fork _ _, .stem _ => by unfold gjaEqF; repeat gt_step
  | .fork a1 a2, .fork b1 b2 => by
    have ih1 := gjaEq_run a1 b1
    have ih2 := gjaEq_run a2 b2
    have e : decide (Tree.fork a1 a2 = Tree.fork b1 b2) =
        (decide (a1 = b1) && decide (a2 = b2)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [e]
    unfold gjaEqF
    repeat gt_step

theorem gjaDec_run {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    Tree.Run gjaProg [.fork (gjaCxCode Γ) (.fork (gjaTyCode A) (.fork (gjaTmCode t) (gjaTmCode u)))]
      gjaDecF (gtBool (decide (gjaRCode (gjaNorm t) = gjaRCode (gjaNorm u)))) := by
  have ht := gjaNorm_run t
  have hu := gjaNorm_run u
  have he := gjaEq_run (gjaRCode (gjaNorm t)) (gjaRCode (gjaNorm u))
  unfold gjaDecF
  repeat gt_step

/-! ## The trees -/

/-- **The normal form tree.** -/
def gjaNormT : Tree := Tree.fxEntry gjaProg 7

/-- **The decision tree** for equations between open terms of the fragment. -/
def gjaDecT : Tree := Tree.fxEntry gjaProg 9

/-- The input of the normal form tree. -/
def gjaNormIn {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) : Tree :=
  .fork (gjaCxCode Γ) (.fork (gjaTyCode A) (gjaTmCode t))

/-- The input of the decision tree. -/
def gjaDecIn {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) : Tree :=
  .fork (gjaCxCode Γ) (.fork (gjaTyCode A) (.fork (gjaTmCode t) (gjaTmCode u)))

theorem gjaNormT_spec {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) (r : Tree) :
    Tree.Eval gjaNormT (gjaNormIn t) r ↔ r = gjaRCode (gjaNorm t) :=
  ((Tree.fxCompile_exact gjaProg gjaProg_wf (f := 7) (body := gjaNormF) rfl).2 _ r).symm.trans
    ⟨fun h => Tree.Run.det h (gjaNorm_run t), fun h => h ▸ gjaNorm_run t⟩

/-- **The normal form tree computes round 7's normal form**, written with levels. -/
theorem gjaNormT_spec' {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) (r : Tree) :
    Tree.Eval gjaNormT (gjaNormIn t) r ↔ r = gjaRCode (gjaLvNf (gjaStd Γ) Γ.length (gjNorm t)) := by
  rw [gjaNormT_spec, gjaNorm_eq]

/-- Two terms get the same output from the normal form tree exactly when they
have the same normal form. -/
theorem gjaNormT_eq_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    gjaRCode (gjaNorm t) = gjaRCode (gjaNorm u) ↔ gjNorm t = gjNorm u := by
  constructor
  · intro h
    have h' := gjaRCode_inj h
    rw [gjaNorm_eq, gjaNorm_eq] at h'
    exact eq_of_heq (gjaLvNf_inj (gjaStd_inj Γ) _ _ h').2
  · intro h
    rw [gjaNorm_eq, gjaNorm_eq, h]

theorem gjaDecT_spec {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) (r : Tree) :
    Tree.Eval gjaDecT (gjaDecIn t u) r ↔
      r = gtBool (decide (gjaRCode (gjaNorm t) = gjaRCode (gjaNorm u))) :=
  ((Tree.fxCompile_exact gjaProg gjaProg_wf (f := 9) (body := gjaDecF) rfl).2 _ r).symm.trans
    ⟨fun h => Tree.Run.det h (gjaDec_run t u), fun h => h ▸ gjaDec_run t u⟩

/-- **The tree decides every equation between open terms of the fragment in
`TT.pres`**: it answers `tt` exactly on the derivable ones. -/
theorem gjaDecT_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    Tree.Eval gjaDecT (gjaDecIn t u) Tree.tt ↔ Derivable Examples.TT.pres (gjEqJ t u) := by
  rw [gjaDecT_spec, gjaDecide_iff, ← gjaNormT_eq_iff]
  by_cases h : gjaRCode (gjaNorm t) = gjaRCode (gjaNorm u) <;> simp [h, gtBool, Tree.tt]

/-- ... and `ff` exactly on the others. -/
theorem gjaDecT_ff_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    Tree.Eval gjaDecT (gjaDecIn t u) Tree.ff ↔ ¬ Derivable Examples.TT.pres (gjEqJ t u) := by
  rw [gjaDecT_spec, gjaDecide_iff, ← gjaNormT_eq_iff]
  by_cases h : gjaRCode (gjaNorm t) = gjaRCode (gjaNorm u) <;> simp [h, gtBool, Tree.ff]

end Gat
end TreeCalculus

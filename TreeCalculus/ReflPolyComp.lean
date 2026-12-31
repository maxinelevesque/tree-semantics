/-
# Checked binary-word homomorphisms

Binary words are lists of booleans, encoded by `leaf` for the empty word,
`stem` for false, and `fork leaf` for true. Each fixed pair of output words
specifies a homomorphism by substituting the corresponding word for each input
symbol. This independent word-level specification is compiled to a threaded
fold in the checked language.

**`rpc_check`** states that every compiled pair passes `rptCheck`.
**`rpc_spec`** states that its compiled tree computes the encoded word
homomorphism on every encoded word, with an arbitrary safe tail.
**`rpc_sig_deg`** establishes degree one; **`rpc_linear`** gives an
`EvalC` step bound linear in the length of the input word.

This is a small completeness fragment for word transductions, not the
Bellantoni–Cook characterization (1992, [prior-cost: Rec]) or Leivant's
word recurrence (1995, [Rec]). The fold uses a single threaded result;
Dal Lago–Martini–Zorzi (2010, [Abs]) use sharing for general ramified tree
recurrence.

Not proved here. A checked own-tier interpreter, a strict hierarchy from one,
finite-state transducers in general, and completeness for polynomial-time
machines or safe recursion are not established. No relation to disp's
evaluator is established.
-/
import TreeCalculus.ReflPolyEx

namespace TreeCalculus
namespace Tree

/-- Encode a word in front of an arbitrary tree tail. -/
def rpcEncode : List Bool → Tree → Tree
  | [], s => s
  | false :: w, s => stem (rpcEncode w s)
  | true :: w, s => fork leaf (rpcEncode w s)

/-- A word homomorphism, independently defined on lists. -/
def rpcMap (a b : List Bool) : List Bool → List Bool
  | [] => []
  | false :: w => a ++ rpcMap a b w
  | true :: w => b ++ rpcMap a b w

theorem rpcEncode_append (a b : List Bool) (s : Tree) :
    rpcEncode (a ++ b) s = rpcEncode a (rpcEncode b s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [rpcEncode, ih]

/-- An expression that prefixes a fixed word to the safe variable. -/
def rpcExpr : List Bool → FO
  | [] => .var 0
  | false :: w => .stem (rpcExpr w)
  | true :: w => .fork .leaf (rpcExpr w)

def rpcSt : List Bool → RptPoly
  | [] => .c 1
  | false :: w => .add (rpcSt w) (.c 1)
  | true :: w => .add (.add (.c 1) (rpcSt w)) (.c 1)

def rpcSz : List Bool → RptPoly
  | [] => .c 0
  | false :: w => .add (rpcSz w) (.c 1)
  | true :: w => .add (.add (.c 1) (rpcSz w)) (.c 1)

theorem rpc_an (sigs : List RptSig) (w : List Bool) :
    rptAn sigs [.sf, .nrm, .no] (rpcExpr w) = some (rpcSt w, rpcSz w, [1]) := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [rpcExpr, rpcSt, rpcSz, rptAn, ih, rptVAdd]

def rpcSig (w : List Bool) : RptSig :=
  ⟨.add (rpcSt w) (.c 2), .add (rpcSz w) (rptMulC 0 (.add .x (.c 1))), 1⟩

theorem rpc_defSig (sigs : List RptSig) (w : List Bool) :
    rptDefSig sigs (.plain (rpcExpr w)) = some (rpcSig w) := by
  simp [rptDefSig, rpc_an, rpcSig, rptSplit]

/-- Base is identity; the two steps emit the selected words. -/
def rpcDefs (a b : List Bool) : List RptDef :=
  [.plain (rpcExpr []), .plain (rpcExpr a), .plain (rpcExpr b),
    .fold 0 1 2 .keep .keep .keep]

def rpcSigs (a b : List Bool) : List RptSig := (rptCheck (rpcDefs a b)).getD []

/-- **Every fixed binary-word homomorphism compiles to a checked program.** -/
theorem rpc_check (a b : List Bool) : rptCheck (rpcDefs a b) = some (rpcSigs a b) := by
  simp [rpcSigs, rptCheck, rpcDefs, rptCheckAux, rptDefSig, rpc_an, rptSplit]

theorem rpc_st_deg (w : List Bool) : (rpcSt w).deg = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [rpcSt, RptPoly.deg, ih]

/-- The fold has a linear step bound, for every pair of fixed output words. -/
theorem rpc_sig_deg (a b : List Bool) :
    ∃ σ, (rpcSigs a b)[3]? = some σ ∧ σ.st.deg = 1 := by
  simp [rpcSigs, rptCheck, rpcDefs, rptCheckAux, rptDefSig, rpc_an, rptSplit,
    rptFoldT, RptPoly.deg, rpc_st_deg, rpcSt]

abbrev rpcP (a b : List Bool) : List FO := rptProg (rpcDefs a b)

theorem rpc_expr_run (P : List FO) (w : List Bool) (env : List Tree) (s : Tree)
    (h : env[0]? = some s) : Run P env (rpcExpr w) (rpcEncode w s) := by
  induction w with
  | nil => exact .var h
  | cons x xs ih =>
    cases x with
    | false => exact .stem ih
    | true => exact .fork .leaf ih

theorem rpc_plain_run (a b w : List Bool) (i : Nat) (n s : Tree) :
    Run (rpcP a b) [fork n s] ((RptDef.plain (rpcExpr w)).body i) (rpcEncode w s) :=
  .caseFork (.var rfl) (rpc_expr_run _ _ _ _ rfl)

theorem rpc_fold_run (a b : List Bool) : ∀ (w : List Bool) (p s : Tree),
    Run (rpcP a b) [fork (fork (rpcEncode w leaf) p) s]
      (rptFoldBody 3 0 1 2 .keep .keep .keep) (rpcEncode (rpcMap a b w) s)
  | [], p, s => by
    have h0 := rpc_plain_run a b [] 0 (fork leaf p) s
    repeat rpt_step
  | false :: w, p, s => by
    have ih := rpc_fold_run a b w p s
    have h1 := rpc_plain_run a b a 1 (fork (stem (rpcEncode w leaf)) p) (rpcEncode (rpcMap a b w) s)
    rw [rpcMap, rpcEncode_append]
    repeat rpt_step
  | true :: w, p, s => by
    have h0 := rpc_fold_run a b [] p s
    have ih := rpc_fold_run a b w p s
    have h2 := rpc_plain_run a b b 2 (fork (fork leaf (rpcEncode w leaf)) p) (rpcEncode (rpcMap a b w) s)
    rw [rpcMap, rpcEncode_append]
    repeat rpt_step

/-- The checked tree computing the homomorphism. -/
def rpcTree (a b : List Bool) : Tree := fxEntry (rpcP a b) 3

/-- **The compiled tree computes the independent word-level specification.** -/
theorem rpc_spec (a b w : List Bool) (p s : Tree) :
    Eval (rpcTree a b) (fork (fork (rpcEncode w leaf) p) s) (rpcEncode (rpcMap a b w) s) :=
  (rpt_eval_iff (rpc_check a b) (f := 3) rfl _ _).1 (rpc_fold_run a b w p s)

/-- The word encoding has at most two tree nodes per symbol plus its tail. -/
theorem rpc_encode_size (w : List Bool) (s : Tree) :
    size (rpcEncode w s) ≤ 2 * w.length + size s := by
  induction w with
  | nil => simp [rpcEncode]
  | cons x xs ih => cases x <;> simp only [rpcEncode, size, List.length_cons] <;> omega

/-- **Every fixed word homomorphism runs in linear tree steps.** The constant
may depend on the two fixed output words, but not on the input or safe tail. -/
theorem rpc_linear (a b : List Bool) : ∃ C : Nat, ∀ (w : List Bool) (s : Tree),
    ∃ m, EvalC (rpcTree a b) (fork (fork (rpcEncode w leaf) leaf) s)
      (rpcEncode (rpcMap a b w) s) m ∧ m ≤ C * (2 * w.length + 4) + 18 := by
  obtain ⟨σ, hσ, hdeg⟩ := rpc_sig_deg a b
  refine ⟨rptW (rpcP a b) * σ.st.coef, fun w s => ?_⟩
  obtain ⟨r, m, hE, hm⟩ := rpt_poly_deg (rpc_check a b) hσ (fork (rpcEncode w leaf) leaf) s
  have he := hE.eval.det (rpc_spec a b w leaf s)
  subst r
  rw [hdeg, Nat.pow_one] at hm
  have hs := rpc_encode_size w leaf
  simp only [size] at hs
  have hbound := Nat.mul_le_mul_left (rptW (rpcP a b) * σ.st.coef)
    (show size (fork (rpcEncode w leaf) leaf) + 1 ≤ 2 * w.length + 4 by
      simp only [size]; omega)
  exact ⟨m, hE, Nat.le_trans hm (Nat.add_le_add_right hbound 18)⟩

end Tree
end TreeCalculus

/-
# Which declarations can affect received certificates?

Append an arbitrary list of operations returning the distinguished sort.
The arities may disagree between the two presentations. The two received
terms only use slots 1 and 2. Conversion can request arbitrary sort
equalities, but the only sort is nullary and there are no sort axioms.
-/
import TreeCalculus.GatFormationPushPrefix

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gfp5Pres (xs : List Ctx) : Pres :=
  gnpReceiverPres ++ xs.map (fun Δ => Decl.op Δ gnpSort)

theorem gfp5_lookup (xs : List Ctx) (k : Nat) :
    (gfp5Pres xs)[k+1]? = none ∨ ∃ Δ, (gfp5Pres xs)[k+1]? = some (.op Δ gnpSort) := by
  rcases k with _ | _ | k
  · exact .inr ⟨[], rfl⟩
  · exact .inr ⟨[gnpSort], rfl⟩
  · change (xs.map (fun Δ => Decl.op Δ gnpSort))[k]? = none ∨
      ∃ Δ, (xs.map (fun Δ => Decl.op Δ gnpSort))[k]? = some (.op Δ gnpSort)
    rw [List.getElem?_map]
    cases xs[k]? with
    | none => exact .inl rfl
    | some Δ => exact .inr ⟨Δ, rfl⟩

/-- The two empty-telescope checks also cover malformed argument lists. -/
theorem gfp5_nil (P Q : Pres) (σ ts us : List Tm) (d : Deriv) :
    check P (.args [] σ ts []) d = check Q (.args [] σ ts []) d ∧
    check P (.argsEq [] σ ts us []) d = check Q (.argsEq [] σ ts us []) d := by
  have hc : ∀ e, check P (.ctx []) e = check Q (.ctx []) e := by intro e; cases e <;> rfl
  constructor
  · cases d <;> cases ts <;> first | rfl | apply hc
  · cases d <;> cases ts <;> cases us <;> first | rfl | apply hc

inductive gfp5Fragment : Judgement → Prop where
  | sort (i : Nat) (σ : List Tm) : gfp5Fragment (.sort [] ⟨i, σ⟩)
  | eq (i : Nat) (σ : List Tm) (j : Nat) (τ : List Tm) :
      gfp5Fragment (.sortEq [] ⟨i, σ⟩ ⟨j, τ⟩)
  | zero (A : Srt) : gfp5Fragment (.tm [] gnpZero A)
  | neg (A : Srt) : gfp5Fragment (.tm [] (gnpNeg gnpZero) A)
  | arg : gfp5Fragment (.args [] [gnpZero] [gnpZero] [gnpSort])

theorem gfp5_and {a b c d : Bool} (h : a = b) (k : c = d) : (a && c) = (b && d) := by
  rw [h, k]

theorem gfp5_check (xs ys : List Ctx) (d : Deriv) :
    ∀ {J : Judgement}, gfp5Fragment J →
      check (gfp5Pres xs) J d = check (gfp5Pres ys) J d := by
  induction d <;> intro J h <;> cases h <;> try rfl
  case sortSym.sort d ih i σ =>
    cases i with
    | zero => exact (gfp5_nil _ _ σ σ [] d).1
    | succ k =>
      rcases gfp5_lookup xs k with hx | ⟨_, hx⟩ <;>
        rcases gfp5_lookup ys k with hy | ⟨_, hy⟩ <;> simp only [check, hx, hy]
  case op.zero d ih A =>
    exact congrArg (fun b => (gnpSort.subst []).beq A && b)
      (gfp5_nil (gfp5Pres xs) (gfp5Pres ys) [] [] [] d).1
  case op.neg d ih A =>
    exact congrArg (fun b => (gnpSort.subst [gnpZero]).beq A && b) (ih .arg)
  case conv.zero A d e id ie B =>
    cases A; cases B
    exact gfp5_and (id (.zero _)) (ie (.eq _ _ _ _))
  case conv.neg A d e id ie B =>
    cases A; cases B
    exact gfp5_and (id (.neg _)) (ie (.eq _ _ _ _))
  case sortRefl.eq d ih i σ j τ =>
    exact congrArg (fun b => (Srt.mk i σ).beq ⟨j, τ⟩ && b) (ih (.sort i σ))
  case sortSymm.eq d ih i σ j τ => exact ih (.eq j τ i σ)
  case sortTrans.eq B d e id ie i σ j τ =>
    cases B
    exact gfp5_and (id (.eq i σ _ _)) (ie (.eq _ _ j τ))
  case sortCong.eq d ih i σ j τ =>
    cases i with
    | zero =>
      exact congrArg (fun b => (0 == j) && b)
        (gfp5_nil (gfp5Pres xs) (gfp5Pres ys) σ σ τ d).2
    | succ k =>
      rcases gfp5_lookup xs k with hx | ⟨_, hx⟩ <;>
        rcases gfp5_lookup ys k with hy | ⟨_, hy⟩ <;> simp only [check, hx, hy]
  case sortAx.eq k σ d ih i _ j _ =>
    cases k with
    | zero => rfl
    | succ k =>
      rcases gfp5_lookup xs k with hx | ⟨_, hx⟩ <;>
        rcases gfp5_lookup ys k with hy | ⟨_, hy⟩ <;> simp only [check, hx, hy]
  case argsCons.arg d e id ie =>
    exact gfp5_and (id (.zero (gnpSort.subst [gnpZero])))
      (gfp5_nil (gfp5Pres xs) (gfp5Pres ys) [gnpZero] [] [] e).1

/-- Equality for every supplied proof, including proofs rejected on both sides. -/
theorem gfp5_received (xs ys : List Ctx) (r : Bool) (d : Deriv) :
    check (gfp5Pres xs) (gnpReceivedJ r) d = check (gfp5Pres ys) (gnpReceivedJ r) d := by
  rw [gnpReceivedJ_eq]
  cases r
  · exact gfp5_check xs ys d (.zero _)
  · exact gfp5_check xs ys d (.neg _)

end TreeCalculus.Gat

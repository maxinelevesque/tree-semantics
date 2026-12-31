/-
# Literal indexed boxes and a finite heterogeneous certificate checker

**`gh14Box_code`** records the actual indexed search adapter in each box.
**`gh14Atom_inj`** distinguishes the private atom codes. **`gh14R_size`**
identifies proof grade with complete serialized certificate size. Foreign
quotation stores and checks its actual foreign proof; reflection checks a
strict grade/size guard. The internal inclusion production is justified by
an explicit quotation/reflection transformer in the subsequent soundness
module, rather than by a soundness assumption about either scheme.

Not proved here. Compilation, simultaneous soundness, diagonal execution,
modal inequalities and heterogeneous cooperation are subsequent clients.
This is a separate checker; old boxes keep their old interpretation.
-/
import TreeCalculus.GatBoundConExecOwnGames
import TreeCalculus.GatTilingAgent
import TreeCalculus.GatBudgetKnowCrossPrivate
import TreeCalculus.GatSearchClosedSized

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gh14Index (i : Bool) : Tree := gtBool i

def gh14Decode : Tree → Option Bool
  | .leaf => some false
  | .stem .leaf => some true
  | _ => none

@[simp] theorem gh14Decode_index (i : Bool) : gh14Decode (gh14Index i)=some i := by
  cases i <;> rfl

def gh14PairT (a : Tree) : Tree := .fork (.stem (.fork .leaf (.stem a))) gtiI

theorem gh14Pair_run (a z : Tree) : Tree.EvalC (gh14PairT a) z (.fork a z) 7 :=
  (Tree.EvalC.s (Tree.EvalC.k (.stem a) z) (gtiI_run z) (Tree.EvalC.stem a z)).cast (by omega)

/-- The literal indexed search adapter; each scheme really runs this code. -/
def gh14SearchOf (S : Tree) (i : Bool) : Tree := gfbComp S (gh14PairT (gh14Index i))

theorem gh14SearchOf_eval (S : Tree) (i : Bool) (q r : Tree) :
    Tree.Eval (gh14SearchOf S i) q r ↔ Tree.Eval S (.fork (gh14Index i) q) r := by
  constructor
  · intro h
    obtain ⟨v,hv,hr⟩ := gfbComp_inv h
    have he := Tree.Eval.det hv (gh14Pair_run (gh14Index i) q).eval
    subst he
    exact hr
  · exact fun h => gfbComp_eval (gh14Pair_run (gh14Index i) q).eval h

def gh14Q (S : Tree) (i : Bool) (kN φ : Tree) : Tree :=
  gbe14OwnQ (gh14SearchOf S i) kN φ

def gh14Box (S : Tree) (i : Bool) (k : Nat) (φ : Tree) : Tree := gh14Q S i (gpwN k) φ

theorem gh14Box_code (S : Tree) (i : Bool) (k : Nat) (φ : Tree) :
    gh14Box S i k φ = gpwEv (gh14SearchOf S i) (.fork (gpwN k) φ) Tree.tt := rfl

/-- Injected private atoms are true closed evaluation facts, with distinct codes. -/
def gh14Atom (n : Nat) : Tree := gpwEv (.fork .leaf Tree.tt) (Tree.num n) Tree.tt

def gh14Private (i : Bool) : Tree := gh14Atom (if i then 1 else 0)

theorem gh14Atom_true (R : Tree) (n : Nat) : gpwTrue R (gh14Atom n) :=
  Tree.eval_iff_ap.1 (Tree.Eval.k Tree.tt (Tree.num n))

theorem gh14Atom_inj {n m : Nat} (h : gh14Atom n=gh14Atom m) : n=m := by
  have he : Tree.num n=Tree.num m := by
    simpa only [gh14Atom,gpwEv,Tree.fork.injEq,and_true,true_and] using h
  have hf := congrArg gpwFuel he
  simpa only [gpwFuel_num] using hf

def gh14CrossTag : Tree := .fork (.stem .leaf) .leaf

def gh14InclTag : Tree := .fork (.stem .leaf) (.stem .leaf)

def gh14Quote (j : Bool) (kN p : Tree) : Tree := .stem (.fork (gh14Index j) (.fork kN p))

def gh14Refl (j : Bool) (kN φ w : Tree) : Tree :=
  .fork gh14CrossTag (.fork (gh14Index j) (.fork kN (.fork φ w)))

def gh14Incl (j : Bool) (a b φ : Tree) : Tree :=
  .fork gh14InclTag (.fork (gh14Index j) (.fork a (.fork b φ)))

def gh14ReflC (S t pl : Tree) : Option (Tree × Nat) :=
  match pl with
  | .fork jN (.fork kN (.fork φ w)) =>
    match gh14Decode jN with
    | some j => gbe14OwnReflC (gh14SearchOf S j) t (.fork kN (.fork φ w))
    | none => none
  | _ => none

/-- A checked one-way inclusion price, derived later from literal proof transformation. -/
def gh14InclC (S : Tree) (i : Bool) (t pl : Tree) : Option (Tree × Nat) :=
  match pl with
  | .fork jN (.fork a (.fork b φ)) =>
    match gh14Decode jN with
    | some j =>
      if 2*gpwVal a+2*a.size+φ.size+30 ≤ gpwVal b then
        some (gpwImp (gh14Q S j a φ) (gh14Q S i b φ),t.size) else none
    | none => none
  | _ => none

/-- Old own certificates have literal priority; new recursive productions are
used when the inherited checker rejects. -/
def gh14Chk (S : Tree) (i : Bool) (t : Tree) : Option (Tree × Nat) :=
  match gbe14OwnChk (gh14SearchOf S i) t with
  | some p => some p
  | none =>
    match t with
    | .leaf => some (gh14Private i,1)
    | .stem (.fork jN (.fork kN p)) =>
      match gh14Decode jN with
      | some j => gbe14OwnNecC (gh14SearchOf S j) t kN (gh14Chk S j p)
      | none => none
    | .fork tag pl =>
      if tag = .fork .leaf .leaf then
        match pl with
        | .fork p q => gpwMPC (gh14Chk S i p) (gh14Chk S i q)
        | _ => none
      else if tag = .fork .leaf (Tree.num 1) then
        match pl with
        | .fork kN p => gbe14OwnNecC (gh14SearchOf S i) t kN (gh14Chk S i p)
        | _ => none
      else if tag = gh14CrossTag then gh14ReflC S t pl
      else if tag = gh14InclTag then gh14InclC S i t pl
      else none
    | _ => none
termination_by t.size
decreasing_by all_goals simp_all only [Tree.size] <;> omega

inductive gh14R (S : Tree) : Bool → Tree → Tree → Nat → Prop where
  | core {i t φ c} : gbe14OwnR (gh14SearchOf S i) t φ c → gh14R S i t φ c
  | atomAx (i) : gh14R S i .leaf (gh14Private i) 1
  | mp {i p q φ ψ a b} : gh14R S i p (gpwImp φ ψ) a → gh14R S i q φ b →
      gh14R S i (gbsPMP p q) ψ (a+b+5)
  | nec {i p φ c kN} : gh14R S i p φ c → c≤gpwVal kN →
      gh14R S i (gbe14OwnNec kN p) (gh14Q S i kN φ) (gbe14OwnNec kN p).size
  | quote {i j p φ c kN} : gh14R S j p φ c → c≤gpwVal kN →
      gh14R S i (gh14Quote j kN p) (gh14Q S j kN φ) (gh14Quote j kN p).size
  | refl {i j kN φ w} : gpwVal kN < (gh14Refl j kN φ w).size →
      gh14R S i (gh14Refl j kN φ w) (gpwImp (gh14Q S j kN φ) φ) (gh14Refl j kN φ w).size
  | incl {i pl φ} : gh14InclC S i (.fork gh14InclTag pl) pl=some (φ,(.fork gh14InclTag pl : Tree).size) →
      gh14R S i (.fork gh14InclTag pl) φ (.fork gh14InclTag pl : Tree).size

theorem gh14R_size {S t φ : Tree} {i : Bool} {c : Nat} (h : gh14R S i t φ c) : c=t.size := by
  induction h with
  | core h => exact gbe14OwnR_size h
  | atomAx => rfl
  | mp _ _ ha hb => simp only [gbsPMP,Tree.size]; omega
  | nec => rfl
  | quote => rfl
  | refl => rfl
  | incl => rfl

def gh14Prv (S : Tree) (i : Bool) (k : Nat) (φ : Tree) : Prop :=
  ∃ t c, gh14R S i t φ c ∧ c≤k

theorem gh14Prv_mono {S φ : Tree} {i : Bool} {k l : Nat} (hk : k≤l) :
    gh14Prv S i k φ → gh14Prv S i l φ
  | ⟨t,c,ht,hc⟩ => ⟨t,c,ht,by omega⟩

theorem gh14Core {S φ : Tree} {i : Bool} {k : Nat}
    (h : gbe14OwnPrv (gh14SearchOf S i) k φ) : gh14Prv S i k φ := by
  obtain ⟨t,c,ht,hc⟩ := h
  exact ⟨t,c,.core ht,hc⟩

theorem gh14MP {S φ ψ : Tree} {i : Bool} {a b : Nat}
    (h : gh14Prv S i a (gpwImp φ ψ)) (g : gh14Prv S i b φ) : gh14Prv S i (a+b+5) ψ := by
  obtain ⟨p,c,hp,hc⟩ := h
  obtain ⟨q,d,hq,hd⟩ := g
  exact ⟨_,_,.mp hp hq,by omega⟩

theorem gh14Nec {S φ : Tree} {i : Bool} {m k : Nat}
    (h : gh14Prv S i m φ) (hk : m≤k) : gh14Prv S i (m+(gpwN k).size+6) (gh14Box S i k φ) := by
  obtain ⟨p,c,hp,hc⟩ := h
  refine ⟨_,_,.nec hp (by rw [gpwVal_N];omega),?_⟩
  have hs := gh14R_size hp
  simp only [gbe14OwnNec,Tree.num,Tree.size]
  omega

/-- An explicit foreign proof is stored, then reflected, in the target certificate. -/
def gh14TransferP (j : Bool) (k : Nat) (φ p : Tree) : Tree :=
  gbsPMP (gh14Refl j (gpwN k) φ (Tree.num k)) (gh14Quote j (gpwN k) p)

theorem gh14Index_size (i : Bool) : (gh14Index i).size≤2 := by cases i <;> decide +kernel

theorem gh14Transfer_checked {S p φ : Tree} {i j : Bool} {c k : Nat}
    (hp : gh14R S j p φ c) (hk : c≤k) :
    gh14R S i (gh14TransferP j k φ p) φ (gh14TransferP j k φ p).size := by
  have hg : gpwVal (gpwN k) < (gh14Refl j (gpwN k) φ (Tree.num k)).size := by
    rw [gpwVal_N]
    simp only [gh14Refl,gh14CrossTag,Tree.size,gpwNum_size]
    omega
  have h := gh14R.mp (gh14R.refl (i := i) hg) (gh14R.quote (i := i) hp (by rw [gpwVal_N];exact hk))
  have hs := gh14R_size h
  rw [hs] at h
  exact h

theorem gh14Transfer_size {S p φ : Tree} {j : Bool} {c k : Nat}
    (hp : gh14R S j p φ c) (hk : c≤k) :
    (gh14TransferP j k φ p).size ≤ 2*k+2*(gpwN k).size+φ.size+30 := by
  have hs := gh14R_size hp
  have hi := gh14Index_size j
  simp only [gh14TransferP,gbsPMP,gh14Refl,gh14CrossTag,gh14Quote,Tree.size,gpwNum_size]
  omega

theorem gh14Transfer {S φ : Tree} {i j : Bool} {k : Nat} (h : gh14Prv S j k φ) :
    gh14Prv S i (2*k+2*(gpwN k).size+φ.size+30) φ := by
  obtain ⟨p,c,hp,hk⟩ := h
  exact ⟨_,_,gh14Transfer_checked hp hk,gh14Transfer_size hp hk⟩

end Gat
end TreeCalculus

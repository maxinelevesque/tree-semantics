/-
# Effective evaluation from a finite oracle answer table

**`pco14Step_primrec`** constructs one instruction step from primitive
recursive finite lookups. **`pco14Grid_primrec`** builds the entire bounded
evaluation table by primitive recursion on fuel. **`pco14FiniteEval_eq`**
identifies lookup in that actual finite table with the guarded evaluator.

Not proved here. This ordinary finite-table computation does not by itself
construct the oracle answer table or prove relative universality. Its large
finite grids carry no complexity claim.
-/
import TreeCalculusMathlib.PcaOracleComplete

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- Primitive recursion uses a finite matrix of previous-stage answers. -/
abbrev pco14GridType := List (List (Option Nat))

def pco14Lookup (grid : pco14GridType) (e n : Nat) : Option Nat :=
  ((grid[e]?).getD [])[n]?.getD none

theorem pco14Lookup_primrec :
    Primrec (fun x : pco14GridType × (Nat × Nat) => pco14Lookup x.1 x.2.1 x.2.2) := by
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp .fst (Primrec.fst.comp .snd))
        (Primrec.const []))
      (Primrec.snd.comp .snd))
    (Primrec.const none)

theorem pco14TableOracle_primrec : Primrec₂ pco14TableOracle := by
  unfold pco14TableOracle
  exact Primrec.beq.comp
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0))
    (Primrec.const 1)

set_option maxHeartbeats 800000 in
/-- The whole finite step is constructed, with no function-space computability premise. -/
theorem pco14Step_primrec {α : Type*} [Primcodable α]
    {O : α → Nat → Bool} {p : α → Nat → Nat → Option Nat} {e n : α → Nat}
    (hO : Primrec₂ O)
    (hp : Primrec (fun x : α × (Nat × Nat) => p x.1 x.2.1 x.2.2))
    (he : Primrec e) (hn : Primrec n) :
    Primrec (fun a => pco14Step (O a) (p a) (e a) (n a)) := by
  let a := fun x => (n x).unpair.1
  let m := fun x => (n x).unpair.2
  let t := fun x => (e x - 5) % 4
  let f := fun x => ((e x - 5) / 4).unpair.1
  let g := fun x => ((e x - 5) / 4).unpair.2
  have ha : Primrec a := Primrec.fst.comp (Primrec.unpair.comp hn)
  have hm : Primrec m := Primrec.snd.comp (Primrec.unpair.comp hn)
  have ht : Primrec t := Primrec.nat_mod.comp
    (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4)
  have hd : Primrec (fun x => ((e x - 5) / 4).unpair) := Primrec.unpair.comp
    (Primrec.nat_div.comp (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4))
  have hf : Primrec f := Primrec.fst.comp hd
  have hg : Primrec g := Primrec.snd.comp hd
  have hP {u v : α → Nat} (hu : Primrec u) (hv : Primrec v) :
      Primrec (fun x => p x (u x) (v x)) := hp.comp (Primrec.id.pair (hu.pair hv))
  have hpair : Primrec (fun x => do
      let u ← p x (f x) (n x)
      let v ← p x (g x) (n x)
      pure (Nat.pair u v)) := by
    apply Primrec.option_bind (hP hf hn)
    apply Primrec.option_bind ((hP hg hn).comp .fst)
    exact (Primrec.option_some.comp
      (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd)).to₂
  have hcomp : Primrec (fun x => (p x (g x) (n x)).bind (p x (f x))) := by
    apply Primrec.option_bind (hP hg hn)
    exact (hp.comp (Primrec.fst.pair ((hf.comp .fst).pair .snd))).to₂
  have hprec : Primrec (fun x => if m x = 0 then p x (f x) (a x) else do
      let v ← p x (e x) (Nat.pair (a x) (m x - 1))
      p x (g x) (Nat.pair (a x) (Nat.pair (m x - 1) v))) := by
    apply Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) (hP hf ha)
    apply Primrec.option_bind
      (hP he (Primrec₂.natPair.comp ha (Primrec.nat_sub.comp hm (Primrec.const 1))))
    exact (hp.comp (Primrec.fst.pair ((hg.comp .fst).pair
      (Primrec₂.natPair.comp (ha.comp .fst)
        (Primrec₂.natPair.comp
          ((Primrec.nat_sub.comp hm (Primrec.const 1)).comp .fst) .snd))))).to₂
  have hrfind : Primrec (fun x => do
      let v ← p x ((e x - 5) / 4) (Nat.pair (a x) (m x))
      if v = 0 then some (m x) else p x (e x) (Nat.pair (a x) (m x + 1))) := by
    apply Primrec.option_bind
      (hP (Primrec.nat_div.comp (Primrec.nat_sub.comp he (Primrec.const 5))
        (Primrec.const 4)) (Primrec₂.natPair.comp ha hm))
    change Primrec (fun z : α × Nat => if z.2 = 0 then some (m z.1)
      else p z.1 (e z.1) (Nat.pair (a z.1) (m z.1 + 1)))
    exact Primrec.ite (Primrec.eq.comp .snd (Primrec.const 0))
      (Primrec.option_some.comp (hm.comp .fst))
      ((hP he (Primrec₂.natPair.comp ha (Primrec.succ.comp hm))).comp .fst)
  have hquery : Primrec (fun x => some (if O x (n x) then 1 else 0)) := by
    apply (Primrec.option_some.comp
      (Primrec.cond (hO.comp .id hn) (Primrec.const 1) (Primrec.const 0))).of_eq
    intro x
    simp only [id_eq]
    cases O x (n x) <;> rfl
  have htail := Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) hpair
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) hcomp
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) hprec hrfind))
  have hwhole := Primrec.ite (Primrec.eq.comp he (Primrec.const 0))
    (Primrec.option_some.comp (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp he (Primrec.const 1))
      (Primrec.option_some.comp (Primrec.succ.comp hn))
      (Primrec.ite (Primrec.eq.comp he (Primrec.const 2))
        (Primrec.option_some.comp ha)
        (Primrec.ite (Primrec.eq.comp he (Primrec.const 3))
          (Primrec.option_some.comp hm)
          (Primrec.ite (Primrec.eq.comp he (Primrec.const 4))
            hquery htail))))
  apply hwhole.of_eq
  intro x
  dsimp only [a, m, t, f, g]
  by_cases h0 : e x = 0
  · simp [h0, pco14Step, pco14Head]
  by_cases h1 : e x = 1
  · simp [h1, pco14Step, pco14Head]
  by_cases h2 : e x = 2
  · simp [h2, pco14Step, pco14Head]
  by_cases h3 : e x = 3
  · simp [h3, pco14Step, pco14Head]
  by_cases h4 : e x = 4
  · simp [h4, pco14Step, pco14Head]
  have heq : (e x - 5) + 5 = e x := by omega
  have hhead := pco14Head_tail (e x - 5)
  rw [heq] at hhead
  simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rw [pco14Step, hhead]
  by_cases ht0 : (e x - 5) % 4 = 0
  · simp only [if_pos ht0]
  by_cases ht1 : (e x - 5) % 4 = 1
  · simp only [if_neg ht0, if_pos ht1]
    rfl
  by_cases ht2 : (e x - 5) % 4 = 2
  · simp only [if_neg ht0, if_neg ht1, if_pos ht2]
    have hcounter (k : Nat) (base : Option Nat) (next : Nat → Option Nat) :
        (if k = 0 then base else next (k - 1)) =
          (match k with | 0 => base | j + 1 => next j) := by
      cases k <;> rfl
    exact hcounter (n x).unpair.2
      (p x ((e x - 5) / 4).unpair.1 (n x).unpair.1)
      (fun k => do
        let v ← p x (e x) (Nat.pair (n x).unpair.1 k)
        p x ((e x - 5) / 4).unpair.2 (Nat.pair (n x).unpair.1 (Nat.pair k v)))
  · simp only [if_neg ht0, if_neg ht1, if_neg ht2]

def pco14Grid (table : List Nat) : Nat → pco14GridType
  | 0 => []
  | k + 1 => (List.range (k + 1)).map fun e =>
      (List.range (k + 1)).map fun n =>
        pco14Step (pco14TableOracle table) (pco14Lookup (pco14Grid table k)) e n

theorem pco14Grid_primrec : Primrec₂ pco14Grid := by
  have hstep : Primrec (fun x : (List Nat × (Nat × pco14GridType)) × (Nat × Nat) =>
      pco14Step (pco14TableOracle x.1.1)
        (pco14Lookup x.1.2.2) x.2.1 x.2.2) := by
    have hT : Primrec (fun x : (List Nat × (Nat × pco14GridType)) × (Nat × Nat) =>
        x.1.1) := Primrec.fst.comp .fst
    have hG : Primrec (fun x : (List Nat × (Nat × pco14GridType)) × (Nat × Nat) =>
        x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp .fst)
    apply pco14Step_primrec
    · exact pco14TableOracle_primrec.comp (hT.comp .fst) .snd
    · exact pco14Lookup_primrec.comp
        ((hG.comp .fst).pair .snd)
    · exact Primrec.fst.comp .snd
    · exact Primrec.snd.comp .snd
  have hnext : Primrec₂ (fun table (x : Nat × pco14GridType) =>
      (List.range (x.1 + 1)).map fun e => (List.range (x.1 + 1)).map fun n =>
        pco14Step (pco14TableOracle table) (pco14Lookup x.2) e n) := by
    change Primrec (fun z : List Nat × (Nat × pco14GridType) =>
      (List.range (z.2.1 + 1)).map fun e => (List.range (z.2.1 + 1)).map fun n =>
        pco14Step (pco14TableOracle z.1) (pco14Lookup z.2.2) e n)
    apply Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp .snd)))
    change Primrec (fun z : (List Nat × (Nat × pco14GridType)) × Nat =>
      (List.range (z.1.2.1 + 1)).map fun n =>
        pco14Step (pco14TableOracle z.1.1) (pco14Lookup z.1.2.2) z.2 n)
    apply Primrec.list_map
      ((Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp .snd))).comp .fst)
    change Primrec (fun z : ((List Nat × (Nat × pco14GridType)) × Nat) × Nat =>
      pco14Step (pco14TableOracle z.1.1.1) (pco14Lookup z.1.1.2.2) z.1.2 z.2)
    exact hstep.comp ((Primrec.fst.comp .fst).pair
      ((Primrec.snd.comp .fst).pair .snd))
  exact (Primrec.nat_rec (Primrec.const []) hnext).of_eq fun table k => by
    induction k <;> simp [pco14Grid, *]

def pco14FiniteEval (table : List Nat) (k e n : Nat) : Option Nat :=
  pco14Lookup (pco14Grid table k) e n

theorem pco14Lookup_square (k e n : Nat) (g : Nat → Nat → Option Nat) :
    pco14Lookup ((List.range k).map fun a => (List.range k).map (g a)) e n =
      if e < k ∧ n < k then g e n else none := by
  by_cases he : e < k
  · by_cases hn : n < k
    · simp [pco14Lookup, he, hn]
    · have hnr : (List.range k)[n]? = none :=
        List.getElem?_eq_none (by simpa using (Nat.le_of_not_gt hn))
      simp [pco14Lookup, he, hn]
  · have her : (List.range k)[e]? = none :=
      List.getElem?_eq_none (by simpa using (Nat.le_of_not_gt he))
    simp [pco14Lookup, he]

theorem pco14FiniteEval_eq (table : List Nat) (k e n : Nat) :
    pco14FiniteEval table k e n = pco14Evaln (pco14TableOracle table) k e n := by
  induction k generalizing e n with
  | zero => simp [pco14FiniteEval, pco14Lookup, pco14Grid, pco14Evaln]
  | succ k ih =>
    have hp : pco14Lookup (pco14Grid table k) =
        pco14Evaln (pco14TableOracle table) k := by
      funext e n
      exact ih e n
    rw [pco14FiniteEval, pco14Grid, pco14Lookup_square]
    simp only [pco14Evaln, Nat.lt_succ_iff, hp]

theorem pco14FiniteEval_primrec : Primrec (fun x : (List Nat × Nat) × (Nat × Nat) =>
    pco14FiniteEval x.1.1 x.1.2 x.2.1 x.2.2) := by
  exact pco14Lookup_primrec.comp
    ((pco14Grid_primrec.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)).pair .snd)

end Bridge
end TreeCalculus

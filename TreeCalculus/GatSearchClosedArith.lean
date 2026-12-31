/-
# Arithmetic representation and cost envelopes

Binary operations here act on the actual numeral trees, including malformed
inputs. Canonicality is proved only for numerals produced by the size
operation. Context entries need not be canonical.

* **`gsc14SizeB_size`** bounds the represented size numeral by `2*t.size+1`.
* **`gsc14Add_size`** bounds addition output for arbitrary input shapes.

Not proved here. These arithmetic lemmas alone do not bound proof search.
-/
import TreeCalculus.GatSearchClosedOutput

namespace TreeCalculus
namespace Gat

inductive gsc14Binary : Tree → Prop where
  | zero : gsc14Binary .leaf
  | odd {t} : gsc14Binary t → gsc14Binary (.stem t)
  | even {t} : gsc14Binary t → 0 < gpwVal t → gsc14Binary (.fork .leaf t)

theorem gsc14Binary_inc {t : Tree} (h : gsc14Binary t) : gsc14Binary (gpwInc t) := by
  induction h with
  | zero => exact .odd .zero
  | @odd t ht ih =>
    exact .even ih (by rw [gpwInc_val]; omega)
  | even ht hp => exact .odd ht

theorem gsc14Binary_add {x y : Tree} (hx : gsc14Binary x) (hy : gsc14Binary y) :
    gsc14Binary (gpwAdd x y) := by
  induction hx generalizing y with
  | zero => exact hy
  | @odd x hx ih =>
    cases hy with
    | zero => exact .odd hx
    | @odd y hy =>
      change gsc14Binary (.fork .leaf (gpwInc (gpwAdd x y)))
      exact .even (gsc14Binary_inc (ih hy)) (by rw [gpwInc_val]; omega)
    | even hy hp => exact .odd (ih hy)
  | @even x hx hp ih =>
    cases hy with
    | zero => exact .even hx hp
    | odd hy => exact .odd (ih hy)
    | even hy hq => exact .even (ih hy) (by rw [gpwAdd_val]; omega)

theorem gsc14Binary_size {t : Tree} (h : gsc14Binary t) : t.size ≤ 2*gpwVal t+1 := by
  induction h with
  | zero => simp [Tree.size, gpwVal]
  | odd h ih => simp only [Tree.size, gpwVal]; omega
  | even h hp ih => simp only [Tree.size, gpwVal]; omega

theorem gsc14SizeB_binary (t : Tree) : gsc14Binary (gpwSizeB t) := by
  induction t with
  | leaf => exact .odd .zero
  | stem t ih => exact gsc14Binary_inc ih
  | fork a b ia ib => exact gsc14Binary_inc (gsc14Binary_add ia ib)

theorem gsc14SizeB_size (t : Tree) : (gpwSizeB t).size ≤ 2*t.size+1 := by
  have h := gsc14Binary_size (gsc14SizeB_binary t)
  rw [gpwSizeB_val] at h
  exact h

theorem gsc14Inc_size : ∀ t : Tree, (gpwInc t).size ≤ 2*t.size
  | .leaf => by simp [gpwInc, Tree.size]
  | .stem t => by
    have ih := gsc14Inc_size t
    simp only [gpwInc, Tree.size] at *
    omega
  | .fork a b => by simp only [gpwInc, Tree.size]; omega

theorem gsc14Nat_pow (n : Nat) : n+1 ≤ 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- This loose bound is valid for arbitrary malformed numeral shapes. -/
theorem gsc14Add_size : ∀ x y : Tree, (gpwAdd x y).size ≤ 4 ^ (x.size+y.size)
  | .leaf, y => by
    have hy : y.size ≤ 4^y.size := by have := gsc14Nat_pow y.size; omega
    simpa only [gpwAdd, Tree.size] using Nat.le_trans hy
      (Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : y.size ≤ 1+y.size))
  | .stem x, .leaf => by
    have hx : (.stem x : Tree).size ≤ 4^(.stem x : Tree).size := by have := gsc14Nat_pow (.stem x : Tree).size; omega
    exact Nat.le_trans hx (Nat.pow_le_pow_right (by omega) (by simp [Tree.size]))
  | .stem x, .stem y => by
    have ih := gsc14Add_size x y
    have hi := gsc14Inc_size (gpwAdd x y)
    have hp : 0 < 4 ^ (x.size+y.size) := Nat.pow_pos (by omega)
    simp only [gpwAdd, Tree.size]
    have he : x.size+1+(y.size+1) = (x.size+y.size)+2 := by omega
    rw [he, Nat.pow_add]
    omega
  | .stem x, .fork a y => by
    have ih := gsc14Add_size x y
    have hp : 0 < 4 ^ (x.size+y.size) := Nat.pow_pos (by omega)
    have he : x.size+1+(a.size+y.size+1) = (x.size+y.size)+(a.size+2) := by omega
    simp only [gpwAdd, Tree.size]
    rw [he, Nat.pow_add]
    have hf : 2 ≤ 4 ^ (a.size+2) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ a.size+2)
      have hh : 4 ≤ 4 ^ (a.size+2) := by simpa using this
      omega
    have hm := Nat.mul_le_mul_left (4^(x.size+y.size)) hf
    omega
  | .fork a x, .leaf => by
    have hx : (.fork a x : Tree).size ≤ 4^(.fork a x : Tree).size := by have := gsc14Nat_pow (.fork a x : Tree).size; omega
    exact Nat.le_trans hx (Nat.pow_le_pow_right (by omega) (by simp [Tree.size]))
  | .fork a x, .stem y => by
    have ih := gsc14Add_size x y
    have hp : 0 < 4 ^ (x.size+y.size) := Nat.pow_pos (by omega)
    have he : a.size+x.size+1+(y.size+1) = (x.size+y.size)+(a.size+2) := by omega
    simp only [gpwAdd, Tree.size]
    rw [he, Nat.pow_add]
    have hf : 2 ≤ 4 ^ (a.size+2) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ a.size+2)
      have hh : 4 ≤ 4 ^ (a.size+2) := by simpa using this
      omega
    have hm := Nat.mul_le_mul_left (4^(x.size+y.size)) hf
    omega
  | .fork a x, .fork b y => by
    have ih := gsc14Add_size x y
    have hp : 0 < 4 ^ (x.size+y.size) := Nat.pow_pos (by omega)
    have he : a.size+x.size+1+(b.size+y.size+1) = (x.size+y.size)+(a.size+b.size+2) := by omega
    simp only [gpwAdd, Tree.size]
    rw [he, Nat.pow_add]
    have hf : 4 ≤ 4 ^ (a.size+b.size+2) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ a.size+b.size+2)
      simpa using this
    have hm := Nat.mul_le_mul_left (4^(x.size+y.size)) hf
    omega

/-- The exponential margin absorbs a recursive arithmetic call and increment. -/
theorem gsc14Arith_absorb {r n : Nat} (h : r+2 ≤ n) :
    10000*16^r + 100*(16^r+1)+1000 ≤ 10000*16^n := by
  have hp : 0 < 16^r := Nat.pow_pos (by omega)
  have hn := Nat.pow_le_pow_right (by omega : 0 < 16) h
  rw [Nat.pow_add] at hn
  have hm := Nat.mul_le_mul_left 10000 hn
  omega

theorem gsc14Add_cost_size : ∀ x y : Tree,
    gsuAddCost x y ≤ 10000*16^(x.size+y.size)
  | .leaf, y => by
    have hp : 0 < 16^((.leaf : Tree).size+y.size) := Nat.pow_pos (by omega)
    simp only [gsuAddCost]
    omega
  | .stem x, .leaf => by
    have hp : 0 < 16^((.stem x : Tree).size+(.leaf : Tree).size) := Nat.pow_pos (by omega)
    simp only [gsuAddCost]
    omega
  | .stem x, .stem y => by
    have ih := gsc14Add_cost_size x y
    have ho := gsc14Add_size x y
    have hp : 4^(x.size+y.size) ≤ 16^(x.size+y.size) := Nat.pow_le_pow_left (by omega) _
    have ha := gsc14Arith_absorb (r := x.size+y.size)
      (n := (.stem x : Tree).size+(.stem y : Tree).size) (by simp [Tree.size]; omega)
    simp only [gsuAddCost, gsc14Sz]
    omega
  | .stem x, .fork a y => by
    have ih := gsc14Add_cost_size x y
    have ha := gsc14Arith_absorb (r := x.size+y.size)
      (n := (.stem x : Tree).size+(.fork a y : Tree).size) (by simp [Tree.size]; omega)
    simp only [gsuAddCost]
    omega
  | .fork a x, .leaf => by
    have hp : 0 < 16^((.fork a x : Tree).size+(.leaf : Tree).size) := Nat.pow_pos (by omega)
    simp only [gsuAddCost]
    omega
  | .fork a x, .stem y => by
    have ih := gsc14Add_cost_size x y
    have ha := gsc14Arith_absorb (r := x.size+y.size)
      (n := (.fork a x : Tree).size+(.stem y : Tree).size) (by simp [Tree.size]; omega)
    simp only [gsuAddCost]
    omega
  | .fork a x, .fork b y => by
    have ih := gsc14Add_cost_size x y
    have ha := gsc14Arith_absorb (r := x.size+y.size)
      (n := (.fork a x : Tree).size+(.fork b y : Tree).size) (by simp [Tree.size]; omega)
    simp only [gsuAddCost]
    omega

theorem gsc14LL_cost_size : ∀ x y : Tree, gsuLLCost x y ≤ 2000*(x.size+y.size+1)
  | .leaf, .leaf => by simp [gsuLLCost, Tree.size]
  | .leaf, .stem y => by simp only [gsuLLCost, Tree.size]; omega
  | .leaf, .fork a y => by simp only [gsuLLCost, gsc14Sz, Tree.size]; omega
  | .stem x, .leaf => by simp only [gsuLLCost, Tree.size]; omega
  | .stem x, .stem y => by
    have ih := gsc14LL_cost_size x y
    simp only [gsuLLCost, Tree.size]; omega
  | .stem x, .fork a y => by
    have ih := gsc14LL_cost_size x y
    simp only [gsuLLCost, Tree.size]; omega
  | .fork a x, .leaf => by simp only [gsuLLCost, gsc14Sz, Tree.size]; omega
  | .fork a x, .stem y => by
    have ih := gsc14LL_cost_size x y
    simp only [gsuLLCost, Tree.size]; omega
  | .fork a x, .fork b y => by
    have ih := gsc14LL_cost_size x y
    simp only [gsuLLCost, Tree.size]; omega

theorem gsc14Pow_ge (n : Nat) : n+1 ≤ 16^(2*n+2) := by
  have h1 := gsc14Nat_pow n
  have h2 : 4^n ≤ 16^n := Nat.pow_le_pow_left (by omega) _
  have h3 : 16^n ≤ 16^(2*n+2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem gsc14SizeB_cost_size : ∀ t : Tree,
    gsuSizeBCost t ≤ 100000*t.size*16^(2*t.size+2)
  | .leaf => by simp [gsuSizeBCost, Tree.size]
  | .stem u => by
    have ih := gsc14SizeB_cost_size u
    have ho := gsc14SizeB_size u
    have hp := gsc14Pow_ge (.stem u : Tree).size
    have hm := Nat.mul_le_mul_left (100000*u.size)
      (Nat.pow_le_pow_right (by omega : 0 < 16)
        (by simp [Tree.size]; omega : 2*u.size+2 ≤ 2*(.stem u : Tree).size+2))
    simp only [gsuSizeBCost, gsc14Sz, Tree.size, Nat.mul_add, Nat.add_mul] at *
    omega
  | .fork a b => by
    have ia := gsc14SizeB_cost_size a
    have ib := gsc14SizeB_cost_size b
    have ha := gsc14SizeB_size a
    have hb := gsc14SizeB_size b
    have hc := gsc14Add_cost_size (gpwSizeB a) (gpwSizeB b)
    have he := gsc14Binary_size (gsc14Binary_add (gsc14SizeB_binary a) (gsc14SizeB_binary b))
    rw [gpwAdd_val, gpwSizeB_val, gpwSizeB_val] at he
    have hp := gsc14Pow_ge (.fork a b : Tree).size
    have hma := Nat.mul_le_mul_left (100000*a.size)
      (Nat.pow_le_pow_right (by omega : 0 < 16)
        (by simp [Tree.size]; omega : 2*a.size+2 ≤ 2*(.fork a b : Tree).size+2))
    have hmb := Nat.mul_le_mul_left (100000*b.size)
      (Nat.pow_le_pow_right (by omega : 0 < 16)
        (by simp [Tree.size]; omega : 2*b.size+2 ≤ 2*(.fork a b : Tree).size+2))
    have hmc := Nat.mul_le_mul_left 10000
      (Nat.pow_le_pow_right (by omega : 0 < 16)
        (by simp only [Tree.size]; omega :
          (gpwSizeB a).size+(gpwSizeB b).size ≤ 2*(.fork a b : Tree).size+2))
    simp only [gsuSizeBCost, gsc14Sz, Tree.size, Nat.mul_add, Nat.add_mul] at *
    omega

end Gat
end TreeCalculus

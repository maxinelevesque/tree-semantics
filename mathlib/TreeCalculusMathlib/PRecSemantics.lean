import Mathlib.Computability.PartrecBasis
import TreeCalculus

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

open Part

/-- Execute a core code as a Mathlib partial function on argument lists. -/
def denote : PRec → List ℕ →. ℕ
  | .zero, _ => Part.some 0
  | .succ, xs => (Part.ofOption xs.head?).map Nat.succ
  | .proj i, xs => Part.ofOption xs[i]?
  | .comp m f gs, xs => (List.Vector.mOfFn fun i : Fin m => denote (gs i) xs).bind
      fun v => denote f v.toList
  | .prec f g, xs => (Part.ofOption xs.head?).bind fun n =>
      n.rec (denote f xs.tail) fun k p => p.bind fun r => denote g (k :: r :: xs.tail)
  | .mu f, xs => Nat.rfind fun n => (denote f (n :: xs)).map fun r => decide (r = 0)

theorem listOf_get {n} (v : List.Vector ℕ n) : listOf n v.get = v.toList := by
  induction n with
  | zero => exact (List.Vector.eq_nil v ▸ rfl)
  | succ n ih =>
    rw [listOf, ← funext (List.Vector.get_tail_succ v)]
    simpa only [List.Vector.get_zero, List.Vector.get_tail_succ,
      ← List.Vector.toList_cons, List.Vector.cons_head_tail] using
      congrArg (v.head :: ·) (ih v.tail)

theorem mem_mOfFn {n} (f : Fin n → Part ℕ) (v : List.Vector ℕ n) :
    v ∈ List.Vector.mOfFn f ↔ ∀ i, v.get i ∈ f i := by
  induction n with
  | zero => simp [List.Vector.mOfFn, List.Vector.eq_nil v]
  | succ n ih =>
    simp only [List.Vector.mOfFn, pure_eq_some, bind_eq_bind, Part.mem_bind_iff,
      Part.mem_some_iff]
    constructor
    · rintro ⟨a, ha, w, hw, rfl⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using (ih _ w).mp hw j
    · intro h
      refine ⟨v.head, ?_, v.tail, (ih _ _).mpr ?_, ?_⟩
      · simpa using h 0
      · intro i; simpa using h i.succ
      · simp

theorem denote_spec (c : PRec) : ∀ xs r, c.Ev xs r ↔ r ∈ denote c xs := by
  induction c with
  | zero => intro xs r; constructor <;> intro h
            · cases h; exact Part.mem_some _
            · have := Part.mem_some_iff.mp h; subst r; exact .zero _
  | succ =>
    intro xs r
    cases xs with
    | nil => constructor
             · intro h; cases h
             · simp [denote]
    | cons x xs =>
      constructor
      · intro h; cases h; simp [denote]
      · intro h; have : r = x + 1 := by simpa [denote] using h
        subst r; exact .succ _ _
  | proj i =>
    intro xs r
    simp only [denote, Part.mem_ofOption, Option.mem_def]
    exact ⟨fun h => by cases h with | proj h => exact h, PRec.Ev.proj⟩
  | comp m f gs ihf ihgs =>
    intro xs r
    simp only [denote, Part.mem_bind_iff, mem_mOfFn]
    constructor
    · intro h
      cases h with
      | comp ys hgs hf =>
        refine ⟨List.Vector.ofFn ys, ?_, ?_⟩
        · intro i; simpa using (ihgs i xs (ys i)).mp (hgs i)
        · apply (ihf _ _).mp
          have he : listOf m ys = (List.Vector.ofFn ys).toList :=
            (congrArg (listOf m) (funext (List.Vector.get_ofFn ys))).symm.trans
              (listOf_get (List.Vector.ofFn ys))
          exact he ▸ hf
    · rintro ⟨v, hv, hf⟩
      apply PRec.Ev.comp v.get (fun i => (ihgs i _ _).mpr (hv i))
      rw [listOf_get]
      exact (ihf _ _).mpr hf
  | prec f g ihf ihg =>
    intro xs r
    cases xs with
    | nil => constructor
             · intro h; cases h
             · simp [denote]
    | cons n xs =>
      simp only [denote, List.head?_cons, List.tail_cons, Part.coe_some, Part.bind_some]
      induction n generalizing r with
      | zero => exact ⟨fun h => by cases h with | precZero h => exact (ihf _ _).mp h,
          fun h => .precZero ((ihf _ _).mpr h)⟩
      | succ n ih =>
        simp only [Part.mem_bind_iff]
        constructor
        · intro h; cases h with
          | precSucc hp hg => exact ⟨_, (ih _).mp hp, (ihg _ _).mp hg⟩
        · rintro ⟨p, hp, hg⟩; exact .precSucc ((ih _).mpr hp) ((ihg _ _).mpr hg)
  | mu f ih =>
    intro xs n
    change f.mu.Ev xs n ↔ n ∈ Nat.rfind (fun k =>
      (denote f (k :: xs)).map fun r => decide (r = 0))
    rw [Nat.mem_rfind]
    simp only [Part.mem_map_iff]
    constructor
    · intro h
      cases h with
      | mu vs h0 hlt =>
        refine ⟨⟨0, (ih _ _).mp h0, rfl⟩, fun {k} hk => ?_⟩
        exact ⟨vs k + 1, (ih _ _).mp (hlt k hk), by simp⟩
    · rintro ⟨⟨r, hr, he⟩, hlt⟩
      have hr0 : r = 0 := by simpa using he
      subst r
      have hpos : ∀ k, k < n → ∃ v, f.Ev (k :: xs) (v + 1) := by
        intro k hk
        obtain ⟨v, hv, hn⟩ := hlt hk
        have hn0 : v ≠ 0 := by simpa using hn
        refine ⟨v - 1, ?_⟩
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)] using (ih _ _).mpr hv
      classical
      let vs k := if hk : k < n then Classical.choose (hpos k hk) else 0
      exact .mu vs ((ih _ _).mpr hr) (fun k hk => by
        simpa [vs, hk] using Classical.choose_spec (hpos k hk))

/-- The list evaluator is partially recursive, including at malformed arities. -/
theorem denote_partrec (c : PRec) : Partrec (denote c) := by
  induction c with
  | zero => exact Computable.const 0
  | succ =>
    exact (Computable.ofOption Primrec.list_head?.to_comp).map
      (Computable.succ.comp Computable.snd).to₂
  | proj i =>
    exact Computable.ofOption
      (Computable.list_getElem?.comp Computable.id (Computable.const i))
  | comp m f gs ihf ihgs =>
    exact (Partrec.vector_mOfFn ihgs).bind
      (ihf.comp (Computable.vector_toList.comp Computable.snd)).to₂
  | prec f g ihf ihg =>
    have hb : Partrec (fun p : List ℕ × ℕ => denote f p.1.tail) :=
      ihf.comp (Primrec.list_tail.to_comp.comp Computable.fst)
    have hs : Partrec₂ (fun (p : List ℕ × ℕ) (q : ℕ × ℕ) =>
        denote g (q.1 :: q.2 :: p.1.tail)) :=
      (ihg.comp (Computable.list_cons.comp (Computable.fst.comp Computable.snd)
        (Computable.list_cons.comp (Computable.snd.comp Computable.snd)
          (Primrec.list_tail.to_comp.comp (Computable.fst.comp Computable.fst))))).to₂
    exact (Computable.ofOption Primrec.list_head?.to_comp).bind
      (Partrec.nat_rec Computable.snd hb hs).to₂
  | mu f ih =>
    exact Partrec.rfind
      ((ih.comp (Computable.list_cons.comp Computable.snd Computable.fst)).map
        (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0)).to_comp.to₂).to₂

end TreeCalculus.Bridge

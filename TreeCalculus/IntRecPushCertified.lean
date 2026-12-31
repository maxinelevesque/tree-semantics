/-
# Success derives syntax, scope, typing and same-source code

UNCOMPILED draft. The parser's soundness is proved from finite raw syntax.
Combined with irpCompiler_exact, a successful executing compiler determines
the admitted source, its transformed AST, its literal executable, and typing.
These facts are conclusions, not fields supplied by the receiver.

Not proved here. Runtime modal syntax is not admitted. The partial categorical
model, general effective signature and typed source FairBot remain separate.
-/
import TreeCalculus.IntRecPushRuntime

namespace TreeCalculus
open Tree

theorem irpScope_num (d i : Nat) : irpScope d (num i) = decide (i < d) := by
  induction d generalizing i with
  | zero => simp [irpScope]
  | succ d ih => cases i <;> simp [num, irpScope, ih, Nat.succ_lt_succ_iff]

theorem irpRead_complete (e : irpNat) : ∀ d, irpNatNeed e ≤ d →
    irpRead d (irs14TmCode (irpNatSource e)) = some e := by
  induction e with
  | var i =>
      intro d hd
      change i + 1 ≤ d at hd
      simp [irpNatSource, irs14TmCode, irpRead_fork, irpScope_num, show i < d by omega, irpUnary_num]
  | lit n => intro d hd; simp [irpNatSource, irs14TmCode, irpRead_fork, irs14Num_eq,
      r15CodeIsNum_num, irpUnary_num]
  | succ e ih =>
      intro d hd
      simp [irpNatSource, irs14TmCode, irpRead_fork, irs14Num_eq, ih d hd]
  | pred e ih =>
      intro d hd
      simp [irpNatSource, irs14TmCode, irpRead_fork, irs14Num_eq, ih d hd]
  | letE a b ih ih' =>
      intro d hd
      have ha : irpNatNeed a ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
      have hb : irpNatNeed b ≤ d + 1 := by
        have := Nat.le_trans (Nat.le_max_right (irpNatNeed a) (irpNatNeed b - 1)) hd
        omega
      simp [irpNatSource, irs14TmCode, irpRead_fork, irs14Num_eq, ih d ha, ih' (d+1) hb]

/-- Parser success certifies exactly the independently typed embedding. -/
theorem irpRead_sound (t : Tree) (d : Nat) (e : irpNat) (h : irpRead d t = some e) :
    t = irs14TmCode (irpNatSource e) ∧ irpNatNeed e ≤ d := by
  have key : ∀ N (u : Tree), u.size ≤ N → ∀ d e, irpRead d u = some e →
      u = irs14TmCode (irpNatSource e) ∧ irpNatNeed e ≤ d := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro u hsize d e hu
      cases u with
      | leaf => cases hu
      | stem u => cases hu
      | fork tag p =>
        by_cases h1 : tag = num 1
        · cases hs : irpScope d p with
          | false => simp [irpRead_fork, h1, hs] at hu
          | true =>
              obtain ⟨i, rfl, hi⟩ := (irpScope_spec d p).mp hs
              have he : irpNat.var i = e := by
                simpa [irpRead_fork, irs14Num_eq, h1, hs, irpUnary_num] using hu
              subst e
              exact ⟨by simp [h1, irpNatSource, irs14TmCode], by simp only [irpNatNeed]; omega⟩
        · by_cases h14 : tag = num 14
          · cases hn : r15CodeIsNum p with
            | false => simp [irpRead_fork, irs14Num_eq, h14, hn] at hu
            | true =>
                obtain ⟨n, rfl⟩ := (r15CodeIsNum_spec p).mp hn
                have he : irpNat.lit n = e := by
                  simpa [irpRead_fork, irs14Num_eq, h1, h14, hn, irpUnary_num] using hu
                subst e
                exact ⟨by simp [h14, irpNatSource, irs14TmCode], Nat.zero_le _⟩
          · by_cases h3 : tag = num 3
            · cases p with
              | leaf => simp [irpRead_fork, irs14Num_eq, h3] at hu
              | stem p => simp [irpRead_fork, irs14Num_eq, h3] at hu
              | fork f a =>
                have ha : a.size < N := by simp only [Tree.size] at hsize ⊢; omega
                by_cases hs : f = irs14TmCode .succ
                · cases hr : irpRead d a with
                  | none => simp [irpRead_fork, irs14Num_eq, h3, hs, hr] at hu
                  | some a' =>
                      have he : irpNat.succ a' = e := by
                        simpa [irpRead_fork, irs14Num_eq, h1, h14, h3, hs, hr] using hu
                      subst e
                      obtain ⟨hast, hneed⟩ := ih a.size ha a (Nat.le_refl _) d a' hr
                      exact ⟨by simp [irpNatSource, irs14TmCode, h3, hs, hast], hneed⟩
                · by_cases hp : f = irs14TmCode .pred
                  · cases hr : irpRead d a with
                    | none => simp [irpRead_fork, irs14Num_eq, h3, hp, hr] at hu
                    | some a' =>
                        have he : irpNat.pred a' = e := by
                          simpa [irpRead_fork, irs14TmCode, irs14Num_eq, h1, h14, h3, hs, hp, hr] using hu
                        subst e
                        obtain ⟨hast, hneed⟩ := ih a.size ha a (Nat.le_refl _) d a' hr
                        exact ⟨by simp [irpNatSource, irs14TmCode, h3, hp, hast], hneed⟩
                  · cases f with
                    | leaf => simp [irpRead_fork, irs14Num_eq, h3, hs, hp] at hu
                    | stem f => simp [irpRead_fork, irs14Num_eq, h3, hs, hp] at hu
                    | fork lt lp =>
                      cases lp with
                      | leaf => simp [irpRead_fork, irs14Num_eq, h3, hs, hp] at hu
                      | stem lp => simp [irpRead_fork, irs14Num_eq, h3, hs, hp] at hu
                      | fork ty b =>
                        by_cases hl : lt = num 2 ∧ ty = irs14TyCode .nat
                        · cases har : irpRead d a with
                          | none => simp [irpRead_fork, irs14Num_eq, h3, hl, har] at hu
                          | some a' =>
                            cases hbr : irpRead (d+1) b with
                            | none => simp [irpRead_fork, irs14TmCode, irs14Num_eq, h3, hl, har, hbr] at hu
                            | some b' =>
                              have he : irpNat.letE a' b' = e := by
                                simpa [irpRead_fork, irs14TmCode, irs14Num_eq, h1, h14, h3, hs, hp, hl, har, hbr] using hu
                              subst e
                              have hb : b.size < N := by simp only [Tree.size] at hsize ⊢; omega
                              obtain ⟨hast, hna⟩ := ih a.size ha a (Nat.le_refl _) d a' har
                              obtain ⟨hbst, hnb⟩ := ih b.size hb b (Nat.le_refl _) (d+1) b' hbr
                              refine ⟨by simp [irpNatSource, irs14TmCode, h3, hl.1, hl.2, hast, hbst], ?_⟩
                              change max (irpNatNeed a') (irpNatNeed b' - 1) ≤ d
                              omega
                        · simp [irpRead_fork, irs14Num_eq, h3, hs, hp, hl] at hu
            · simp [irpRead_fork, h1, h14, h3] at hu
  exact key t.size t (Nat.le_refl _) d e h

theorem irpRead_spec (d : Nat) (t : Tree) (e : irpNat) :
    irpRead d t = some e ↔ t = irs14TmCode (irpNatSource e) ∧ irpNatNeed e ≤ d := by
  constructor
  · exact irpRead_sound t d e
  · rintro ⟨rfl, he⟩; exact irpRead_complete e d he

/-- The actual successful output slots determine a single typed source. -/
theorem irpCompiler_success (d : Nat) (t ast exe : Tree)
    (h : Eval irpCompiler (.fork (num d) t) (.fork ast exe)) :
    ∃ e : irpNat, t = irs14TmCode (irpNatSource e) ∧ irpNatNeed e ≤ d ∧
      ast = irs14TmCode (irpTransform (irpNatSource e)) ∧
      exe = irs14FullC (fun _ => .leaf) (irpTransform (irpNatSource e)) ∧
      irs14Has [] (List.replicate d .nat) (irpTransform (irpNatSource e)) .nat := by
  have he := h.det (irpCompiler_exact t d)
  cases hr : irpRead d t with
  | none => simp [hr, irpResult] at he
  | some e =>
      obtain ⟨hs, hd⟩ := irpRead_sound t d e hr
      have hp : .fork ast exe = irpPacket e := by simpa only [hr, irpResult] using he
      have hslt := Tree.fork.inj hp
      refine ⟨e, hs, hd, ?_, ?_, irpTransform_typed (irpNat_typed e d hd)⟩
      · simpa only [irpPacket, irpNatFold_source] using hslt.1
      · calc
          exe = irpNatCompile (irpNatFold e) := hslt.2
          _ = irs14FullC (fun _ => .leaf) (irpTransform (irpNatSource e)) := by
            rw [irpNatCompile_source _ (fun _ => .leaf), irpNatFold_source]

theorem irpCompiler_reject (d : Nat) (t : Tree) :
    Eval irpCompiler (.fork (num d) t) .leaf ↔ irpRead d t = none := by
  constructor
  · intro h
    have he := h.det (irpCompiler_exact t d)
    cases hr : irpRead d t with
    | none => rfl
    | some e => simp [hr, irpResult, irpPacket] at he
  · intro h; simpa only [h, irpResult] using irpCompiler_exact t d

theorem irpCompiler_family (n d : Nat) (hd : 1 ≤ d) :
    Eval irpCompiler (.fork (num d) (irs14TmCode (irpNatSource (irpNatFamily n))))
      (irpPacket (irpNatFamily n)) := by
  have hneed : irpNatNeed (irpNatFamily n) ≤ d := by simpa only [irpNatFamily_need] using hd
  simpa only [irpRead_complete _ _ hneed, irpResult] using
    irpCompiler_exact (irs14TmCode (irpNatSource (irpNatFamily n))) d

end TreeCalculus

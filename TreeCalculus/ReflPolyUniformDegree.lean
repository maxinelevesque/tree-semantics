/-
# A closed linear majorant for the actual assembled interpreter degree

**rpu14Uq_linear** bounds the actual checker-produced exponent by
`rpu14DegreeQ rules * (d+1)`, with a source-independent coefficient for each
fixed finite schema list. **rpu14U_runtime_degree_linear** transports this
bound into the actual compiled interpreter's charged runtime theorem.
The original whole table, validator, clock construction and backend are used.

Not proved here. This degree calculation does not prove all-source resource
admission, produce resource certificates or establish a fresh diagonal.
Those operational/compiler obligations are independent of this majorant.
-/
import TreeCalculus.ReflPolyUniformDegreeFront

namespace TreeCalculus
namespace Tree

theorem rpu14Uq_linear (rules : List Rpu14Schema) (d : Nat) :
    rpu14Uq rules d ≤ rpu14DegreeQ rules * (d + 1) := by
  obtain ⟨sigs, hcore, hctx⟩ := rpu14DegreeUCore rules d
  obtain ⟨Z, hbody⟩ := rpu14DegreeUBody hctx (Γ := [.sf, .nrm, .no]) (i := 1) rfl
  obtain ⟨σ, hσ, _hc, ht, _hz⟩ := rpu14DegreeNormal_sig hbody
  have hwhole : rptCheck (rpu14UDefs rules d) = some (sigs ++ [σ]) :=
    rptCheckAux_append (rpu14UCore rules d) (.plain (rpu14UBodyAt d 1)) [] sigs σ hcore hσ
  have hlen : sigs.length = (rpu14UCore rules d).length := (rptCheck_spec hcore).1
  have hentry : (sigs ++ [σ])[rpu14UEntry rules d]? = some σ := by
    change (sigs ++ [σ])[(rpu14UCore rules d).length]? = some σ
    rw [← hlen]
    simpa only [Nat.add_zero, List.getElem?_cons_zero] using rpu14Reloc_get sigs [σ] 0
  have hsigs : rpu14USigs rules d = sigs ++ [σ] := by
    simp only [rpu14USigs, hwhole, Option.getD_some]
  have hsig : rpu14USig rules d = σ := by
    simp only [rpu14USig, hsigs, hentry, Option.getD_some]
  change (rpu14USig rules d).st.deg ≤ _
  rw [hsig]
  exact ht

theorem rpu14Uq_uniform_linear (rules : List Rpu14Schema) :
    ∃ Q, ∀ d, rpu14Uq rules d ≤ Q * (d + 1) :=
  ⟨rpu14DegreeQ rules, rpu14Uq_linear rules⟩

theorem rpu14U_runtime_degree_linear (rules : List Rpu14Schema) (d : Nat) (n s : Tree) :
    ∃ r m, EvalC (rpu14UTree rules d) (fork n s) r m ∧
      m ≤ rpu14UC rules d * (n.size + 1) ^ (rpu14DegreeQ rules * (d + 1)) + 18 := by
  obtain ⟨r, m, he, hm⟩ := rpu14U_runtime rules d n s
  have hp := Nat.pow_le_pow_right (show 1 ≤ n.size + 1 by omega) (rpu14Uq_linear rules d)
  have hmul := Nat.mul_le_mul_left (rpu14UC rules d) hp
  exact ⟨r, m, he, Nat.le_trans hm (Nat.add_le_add_right hmul 18)⟩

end Tree
end TreeCalculus

/-
# Soundness of the complete finite source-syntax rule set

**`rpu14Syntax_rules_sound`** proves that the fifteen constructor schemas
authenticate every unary index, descent mode, FO expression, definition and
complete source table. Source validity is established by literal smaller
syntax certificates, so conditional analysis/compilation claims cannot gain
root validity through malformed-context vacuity.

Not proved here. Canonical accepted syntax certificates and the analysis,
peak, compiler and final resource-rule clusters remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertSyntax

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Well_premise {S : Tree → Prop} {ps : List Rpu14Pattern} {ρ : Nat → Tree}
    (hp : ∀ p, p∈ps → S (p.value ρ)) (tag : Nat) (t : Rpu14Pattern)
    (hm : rpu14WellPattern tag t∈ps) : S (rpu14Claim tag [t.value ρ] (stem leaf)) := by
  simpa only [rpu14WellPattern_value] using hp _ hm

theorem rpu14Syntax_rules_sound (S : Tree → Prop)
    (hnum : ∀ t, S (rpu14Claim 40 [t] (stem leaf)) ↔ ∃ n, t=num n)
    (hmode : ∀ t, S (rpu14Claim 41 [t] (stem leaf)) ↔ ∃ m, t=rpu14ModeCode m)
    (hfo : ∀ t, S (rpu14Claim 42 [t] (stem leaf)) ↔ ∃ e, t=rpu14FoCode e)
    (hdef : ∀ t, S (rpu14Claim 43 [t] (stem leaf)) ↔ ∃ d, t=rpu14DefCode d)
    (hdefs : ∀ t, S (rpu14Claim 44 [t] (stem leaf)) ↔ ∃ ds, t=rpu14DefsCode ds) :
    ∀ rule, rule∈rpu14SyntaxRules → rule.Sound S := by
  intro rule hrule
  simp only [rpu14SyntaxRules,List.mem_cons,List.not_mem_nil,or_false] at hrule
  rcases hrule with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro ρ hp
    change S (rpu14Claim 40 [leaf] (stem leaf))
    exact (hnum _).mpr ⟨0,rfl⟩
  · intro ρ hp
    obtain ⟨n,hn⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 0) (by simp [rpu14SyntaxNumSucc]))
    simp only [Rpu14Pattern.value] at hn
    change S (rpu14Claim 40 [stem (ρ 0)] (stem leaf))
    apply (hnum _).mpr
    exact ⟨n+1,by rw [hn];rfl⟩
  · intro ρ hp
    change S (rpu14Claim 41 [num 0] (stem leaf))
    exact (hmode _).mpr ⟨.keep,rfl⟩
  · intro ρ hp
    change S (rpu14Claim 41 [num 1] (stem leaf))
    exact (hmode _).mpr ⟨.fst,rfl⟩
  · intro ρ hp
    change S (rpu14Claim 41 [num 2] (stem leaf))
    exact (hmode _).mpr ⟨.snd,rfl⟩
  · intro ρ hp
    obtain ⟨n,hn⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 0) (by simp [rpu14SyntaxFoVar]))
    simp only [Rpu14Pattern.value] at hn
    change S (rpu14Claim 42 [fork leaf (ρ 0)] (stem leaf))
    apply (hfo _).mpr
    exact ⟨.var n,by rw [hn];rfl⟩
  · intro ρ hp
    change S (rpu14Claim 42 [fork (stem leaf) leaf] (stem leaf))
    exact (hfo _).mpr ⟨.leaf,rfl⟩
  · intro ρ hp
    obtain ⟨e,he⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 0) (by simp [rpu14SyntaxFoStem]))
    simp only [Rpu14Pattern.value] at he
    change S (rpu14Claim 42 [fork (num 2) (ρ 0)] (stem leaf))
    apply (hfo _).mpr
    exact ⟨.stem e,by rw [he];rfl⟩
  · intro ρ hp
    obtain ⟨a,ha⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 0) (by simp [rpu14SyntaxFoFork]))
    simp only [Rpu14Pattern.value] at ha
    obtain ⟨b,hb⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 1) (by simp [rpu14SyntaxFoFork]))
    simp only [Rpu14Pattern.value] at hb
    change S (rpu14Claim 42 [fork (num 3) (fork (ρ 0) (ρ 1))] (stem leaf))
    apply (hfo _).mpr
    exact ⟨.fork a b,by rw [ha,hb];rfl⟩
  · intro ρ hp
    obtain ⟨e,he⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 0) (by simp [rpu14SyntaxFoCase]))
    simp only [Rpu14Pattern.value] at he
    obtain ⟨a,ha⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 1) (by simp [rpu14SyntaxFoCase]))
    simp only [Rpu14Pattern.value] at ha
    obtain ⟨b,hb⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 2) (by simp [rpu14SyntaxFoCase]))
    simp only [Rpu14Pattern.value] at hb
    obtain ⟨c,hc⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 3) (by simp [rpu14SyntaxFoCase]))
    simp only [Rpu14Pattern.value] at hc
    change S (rpu14Claim 42 [fork (num 4) (fork (ρ 0) (fork (ρ 1) (fork (ρ 2) (ρ 3))))] (stem leaf))
    apply (hfo _).mpr
    exact ⟨.case e a b c,by rw [he,ha,hb,hc];rfl⟩
  · intro ρ hp
    obtain ⟨f,hf⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 0) (by simp [rpu14SyntaxFoCall]))
    simp only [Rpu14Pattern.value] at hf
    obtain ⟨e,he⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 1) (by simp [rpu14SyntaxFoCall]))
    simp only [Rpu14Pattern.value] at he
    change S (rpu14Claim 42 [fork (num 5) (fork (ρ 0) (ρ 1))] (stem leaf))
    apply (hfo _).mpr
    exact ⟨.call f e,by rw [hf,he];rfl⟩
  · intro ρ hp
    obtain ⟨e,he⟩ := (hfo _).mp (rpu14Well_premise hp 42 (.var 0) (by simp [rpu14SyntaxDefPlain]))
    simp only [Rpu14Pattern.value] at he
    change S (rpu14Claim 43 [fork leaf (ρ 0)] (stem leaf))
    apply (hdef _).mpr
    exact ⟨.plain e,by rw [he];rfl⟩
  · intro ρ hp
    obtain ⟨f0,hf0⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 0) (by simp [rpu14SyntaxDefFold]))
    simp only [Rpu14Pattern.value] at hf0
    obtain ⟨f1,hf1⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 1) (by simp [rpu14SyntaxDefFold]))
    simp only [Rpu14Pattern.value] at hf1
    obtain ⟨f2,hf2⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 2) (by simp [rpu14SyntaxDefFold]))
    simp only [Rpu14Pattern.value] at hf2
    obtain ⟨ms,hms⟩ := (hmode _).mp (rpu14Well_premise hp 41 (.var 3) (by simp [rpu14SyntaxDefFold]))
    simp only [Rpu14Pattern.value] at hms
    obtain ⟨ml,hml⟩ := (hmode _).mp (rpu14Well_premise hp 41 (.var 4) (by simp [rpu14SyntaxDefFold]))
    simp only [Rpu14Pattern.value] at hml
    obtain ⟨mr,hmr⟩ := (hmode _).mp (rpu14Well_premise hp 41 (.var 5) (by simp [rpu14SyntaxDefFold]))
    simp only [Rpu14Pattern.value] at hmr
    change S (rpu14Claim 43 [fork (stem leaf) (fork (ρ 0) (fork (ρ 1) (fork (ρ 2)
      (fork (ρ 3) (fork (ρ 4) (ρ 5))))))] (stem leaf))
    apply (hdef _).mpr
    exact ⟨.fold f0 f1 f2 ms ml mr,by rw [hf0,hf1,hf2,hms,hml,hmr];rfl⟩
  · intro ρ hp
    change S (rpu14Claim 44 [leaf] (stem leaf))
    exact (hdefs _).mpr ⟨[],rfl⟩
  · intro ρ hp
    obtain ⟨d,hd⟩ := (hdef _).mp (rpu14Well_premise hp 43 (.var 0) (by simp [rpu14SyntaxDefsCons]))
    simp only [Rpu14Pattern.value] at hd
    obtain ⟨ds,hds⟩ := (hdefs _).mp (rpu14Well_premise hp 44 (.var 1) (by simp [rpu14SyntaxDefsCons]))
    simp only [Rpu14Pattern.value] at hds
    change S (rpu14Claim 44 [fork (ρ 0) (ρ 1)] (stem leaf))
    apply (hdefs _).mpr
    exact ⟨d::ds,by rw [hd,hds];rfl⟩

end Tree
end TreeCalculus

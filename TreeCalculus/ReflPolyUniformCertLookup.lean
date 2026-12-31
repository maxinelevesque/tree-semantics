/-
# Finite earlier-table and context lookup certificates

**`rpu14Lookup_frame`** identifies the two structural lookup rules with
actual indexed lookup in a completely framed list. **`rpu14LookupCertificate`**
constructs the accepted source-only trace for every successful original
lookup. **`rpu14Lookup_rules_sound`** embeds the exact relation into a
combined source-analysis theory, including variable and foreign-call tables.

Not proved here. The remaining analysis/peak/compiler clauses and complete
all-source resource-root certificate generator remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertSeal
import TreeCalculus.ReflPolyUniformCertClaims

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

inductive Rpu14Lookup : Tree → Tree → Tree → Prop where
  | zero (x xs : Tree) : Rpu14Lookup (fork (fork leaf x) xs) leaf x
  | succ {xs i y : Tree} (x : Tree) : Rpu14Lookup xs i y →
      Rpu14Lookup (fork (fork leaf x) xs) (stem i) y

theorem rpu14Lookup_frame (xs : List Tree) (i : Nat) (y : Tree) :
    Rpu14Lookup (rpu14FrameList xs) (num i) y ↔ xs[i]?=some y := by
  induction xs generalizing i with
  | nil =>
    constructor
    · intro h;cases h
    · intro h;cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      constructor
      · intro h
        cases h
        rfl
      · intro h
        simp only [List.getElem?_cons_zero,Option.some.injEq] at h
        subst y
        exact .zero _ _
    | succ i =>
      constructor
      · intro h
        cases h with
        | succ _ ht => exact (ih i).mp ht
      · intro h
        exact .succ x ((ih i).mpr h)

def rpu14LookupZeroRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 18 [.fork (.fork .leaf (.var 0)) (.var 1),.leaf] (.var 0),[]⟩
def rpu14LookupSuccRule : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 18 [.fork (.fork .leaf (.var 0)) (.var 1),.stem (.var 2)] (.var 3),
    [rpu14ClaimPattern 18 [.var 1,.var 2] (.var 3)]⟩
def rpu14LookupRules : List Rpu14Schema := [rpu14LookupZeroRule,rpu14LookupSuccRule]

theorem rpu14Lookup_rules_sound (S : Tree → Prop)
    (hl : ∀ xs i y, S (rpu14Claim 18 [xs,i] y) ↔ Rpu14Lookup xs i y) :
    ∀ rule, rule∈rpu14LookupRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14LookupRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · intro ρ hp
    change S (rpu14Claim 18 [fork (fork leaf (ρ 0)) (ρ 1),leaf] (ρ 0))
    exact (hl _ _ _).mpr (.zero _ _)
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 18 [.var 1,.var 2] (.var 3)) (by simp [rpu14LookupSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    change S (rpu14Claim 18 [fork (fork leaf (ρ 0)) (ρ 1),stem (ρ 2)] (ρ 3))
    exact (hl _ _ _).mpr (.succ _ ((hl _ _ _).mp hh))

def rpu14LookupCertificate {rules : List Rpu14Schema} {base : Nat}
    (h0 : rules[base]?=some rpu14LookupZeroRule) (h1 : rules[base+1]?=some rpu14LookupSuccRule) :
    ∀ xs : List Tree, ∀ i y, xs[i]?=some y →
      Rpu14CertProof rules (rpu14Claim 18 [rpu14FrameList xs,num i] y)
  | [],i,y,hi => False.elim (by cases hi)
  | x::xs,0,y,hi => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
    subst y
    exact rpu14CertSeal h0 [x,rpu14FrameList xs] rfl [] rfl
  | x::xs,i+1,y,hi => by
    have p := rpu14LookupCertificate h0 h1 xs i y hi
    exact rpu14CertSeal h1 [x,rpu14FrameList xs,num i,y] rfl [rpu14CertPack p] rfl

end Tree
end TreeCalculus

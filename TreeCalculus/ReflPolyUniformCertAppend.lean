/-
# Framed earlier-table extension certificates

**`rpu14ListAppend_code`** gives exact framed-list concatenation.
**`rpu14Append_rules_sound`** and **`rpu14AppendCertificate`** prove the
two finite constructor rules sound and construct accepted source-only
certificates for every signature/peak-table extension.

Not proved here. Whole-table analysis, peak/compiler/resource-root
certificates and all-source runtime admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertSeal
import TreeCalculus.ReflPolyUniformCertClaims

namespace TreeCalculus
namespace Tree

def rpu14ListAppend : Tree → Tree → Tree
  | leaf,b => b
  | fork (fork leaf x) xs,b => fork (fork leaf x) (rpu14ListAppend xs b)
  | _,_ => leaf

theorem rpu14ListAppend_code (xs ys : List Tree) :
    rpu14ListAppend (rpu14FrameList xs) (rpu14FrameList ys)=rpu14FrameList (xs++ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fork (fork leaf x)) ih

def rpu14AppendNilRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 27 [.leaf,.var 0] (.var 0),[]⟩
def rpu14AppendConsRule : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 27 [.fork (.fork .leaf (.var 0)) (.var 1),.var 2]
    (.fork (.fork .leaf (.var 0)) (.var 3)),
    [rpu14ClaimPattern 27 [.var 1,.var 2] (.var 3)]⟩
def rpu14AppendRules : List Rpu14Schema := [rpu14AppendNilRule,rpu14AppendConsRule]

theorem rpu14Append_rules_sound (S : Tree → Prop)
    (ha : ∀ a b out, S (rpu14Claim 27 [a,b] out) ↔ rpu14ListAppend a b=out) :
    ∀ rule, rule∈rpu14AppendRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14AppendRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · intro ρ hp;exact (ha _ _ _).mpr rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 27 [.var 1,.var 2] (.var 3)) (by simp [rpu14AppendConsRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    apply (ha _ _ _).mpr
    exact congrArg (fork (fork leaf (ρ 0))) ((ha _ _ _).mp hh)

def rpu14AppendCertificate {rules : List Rpu14Schema} {base : Nat}
    (h0 : rules[base]?=some rpu14AppendNilRule) (h1 : rules[base+1]?=some rpu14AppendConsRule) :
    ∀ xs ys : List Tree, Rpu14CertProof rules
      (rpu14Claim 27 [rpu14FrameList xs,rpu14FrameList ys] (rpu14FrameList (xs++ys)))
  | [],ys => rpu14CertSeal h0 [rpu14FrameList ys] rfl [] rfl
  | x::xs,ys => by
    have p := rpu14AppendCertificate h0 h1 xs ys
    exact rpu14CertSeal h1 [x,rpu14FrameList xs,rpu14FrameList ys,rpu14FrameList (xs++ys)] rfl
      [rpu14CertPack p] rfl

end Tree
end TreeCalculus

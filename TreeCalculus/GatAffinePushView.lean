/-
# A fixed local observation model, and why it cannot decide compatibility

Observation model. Peer `v` initially observes exactly its incident edges:
for each edge index `e`, the triple `(src e, dst e, b e)` if `v` is an
endpoint, and nothing otherwise. No other offsets, no global table and no
messages are part of this view. (The D driver is a public centralized
controller and is NOT an instance of this model.)

Result. For the odd hollow triangle, every peer's view coincides with its
view in some compatible instance on the same graph. Hence no function of one
peer's initial view decides compatibility on the triangle: a correct
distributed answer needs communication. This is a lower bound for this
model only; it supplies no message protocol, scheduler or round bound.
-/
import TreeCalculus.GatAffinePushForest
import TreeCalculus.GatAffine15Examples

namespace TreeCalculus
namespace Gat

/-- Peer `v`'s initial view: its incident edges with endpoints and offsets. -/
def r15APView {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (v : Fin n) :
    Fin m → Option (Fin n × Fin n × Bool) :=
  fun e => if G.src e = v ∨ G.dst e = v then some (G.src e, G.dst e, b e) else none

/-- Two offsets indistinguishable to `v`, one compatible and one not, defeat
every decision rule that reads only `v`'s view. -/
theorem r15APView_no_decider {n m : Nat} (G : r15AffineGraph n m) (b b' : r15AffineOffset m)
    (v : Fin n) (hv : ∀ e, r15APView G b v e = r15APView G b' v e)
    (hb : ¬ ∃ x, r15AffineCompatible G b x) (hb' : ∃ x, r15AffineCompatible G b' x)
    (f : (Fin m → Option (Fin n × Fin n × Bool)) → Bool)
    (hf : ∀ c : r15AffineOffset m, f (r15APView G c v) = true ↔ ∃ x, r15AffineCompatible G c x) :
    False := by
  have heq : r15APView G b v = r15APView G b' v := funext hv
  have h1 := (hf b').2 hb'
  rw [← heq] at h1
  exact hb ((hf b).1 h1)

/-- Every peer of the odd triangle sees what it would see in a compatible instance. -/
theorem r15APTriangle_views (v : Fin 3) : ∃ b' : r15AffineOffset 3,
    (∀ e, r15APView r15AffineTriangle r15AffineOdd v e = r15APView r15AffineTriangle b' v e) ∧
      ∃ x, r15AffineCompatible r15AffineTriangle b' x := by
  rcases r15AffineFin3Cases v with rfl | rfl | rfl
  · exact ⟨r15AffineTriple false true true, by decide +kernel,
      r15AffineTriple false false true, by decide +kernel⟩
  · exact ⟨r15AffineTriple false false false, by decide +kernel,
      r15AffineTriple false false false, by decide +kernel⟩
  · exact ⟨r15AffineTriple true false true, by decide +kernel,
      r15AffineTriple false true true, by decide +kernel⟩

/-- No rule reading one peer's initial view decides triangle compatibility. -/
theorem r15APTriangle_no_local_decider (v : Fin 3)
    (f : (Fin 3 → Option (Fin 3 × Fin 3 × Bool)) → Bool)
    (hf : ∀ c : r15AffineOffset 3, f (r15APView r15AffineTriangle c v) = true ↔
      ∃ x, r15AffineCompatible r15AffineTriangle c x) : False := by
  obtain ⟨b', hv, hb'⟩ := r15APTriangle_views v
  exact r15APView_no_decider r15AffineTriangle r15AffineOdd b' v hv r15AffineOdd_no_global hb' f hf

end Gat
end TreeCalculus

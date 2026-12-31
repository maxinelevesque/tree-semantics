/-
UNCOMPILED N2 push-wave draft (roadmap E, partial communication theorem).
No local Lean/lake was run. Outside all frozen closures; imports only the
accepted rooted-forest module.

# A fixed flooding schedule on the incident-view model

Knowledge assumptions, stated explicitly. Every peer `v` knows `n`, `m`, its
own address `v` and the global edge index set `Fin m`; initially it holds the
records `(src e, dst e, b e)` of exactly its incident edges. Nothing else.

Schedule. In every round, for every edge `e'`, each endpoint sends the other
one message: the list of records it currently holds. There are `2m` messages
per round, each carrying at most `m` records (`r15APPayload_le`). The formal
state is the mask `r15APKnow G k v` of held records; a held record's content
is the instance's own triple, copied unchanged from its sender.

Result (labelled partial). After `k` rounds a peer holds exactly the records
of edges with an endpoint reachable by a walk of length at most `k`
(`r15APKnow_iff`); after `n-1` rounds, exactly its component's edges
(`r15APKnow_component`, using the accepted forest length bound); peers in one
component then hold identical records (`r15APKnow_agree`), so any fixed local
rule applied to held records gives them the same output.

Not proved here: an executed tree program for the protocol, priced message
serialization, a proof that a component-local solver run yields the global
D-driver outcome, asynchrony, or optimality of `n-1` rounds.
-/
import TreeCalculus.GatAffine15ForestRoot

namespace TreeCalculus
namespace Gat

def r15APInc {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) (e : Fin m) : Bool :=
  decide (G.src e = v ∨ G.dst e = v)

/-- Records held by `v` after `k` rounds of the fixed flooding schedule. -/
def r15APKnow {n m : Nat} (G : r15AffineGraph n m) : Nat → Fin n → Fin m → Bool
  | 0, v, e => r15APInc G v e
  | k + 1, v, e => r15APKnow G k v e || (List.finRange m).any (fun e' =>
      (decide (G.src e' = v) && r15APKnow G k (G.dst e') e) ||
        (decide (G.dst e' = v) && r15APKnow G k (G.src e') e))

/-- One message carries at most `m` records. -/
theorem r15APPayload_le {n m : Nat} (G : r15AffineGraph n m) (k : Nat) (u : Fin n) :
    ((List.finRange m).filter (r15APKnow G k u)).length ≤ m := by
  have h := List.length_filter_le (r15APKnow G k u) (List.finRange m)
  rw [List.length_finRange] at h
  exact h

def r15APReach {n m : Nat} (G : r15AffineGraph n m) (k : Nat) (v : Fin n) (e : Fin m) : Prop :=
  ∃ w, (G.src e = w ∨ G.dst e = w) ∧ ∃ p : r15AffineWalk G v w, r15AffineWalkLength p ≤ k

theorem r15APKnow_iff {n m : Nat} (G : r15AffineGraph n m) (k : Nat) :
    ∀ (v : Fin n) (e : Fin m), r15APKnow G k v e = true ↔ r15APReach G k v e := by
  induction k with
  | zero =>
    intro v e
    constructor
    · intro h
      have h' : G.src e = v ∨ G.dst e = v := by simpa [r15APKnow, r15APInc] using h
      exact ⟨v, h', .nil v, Nat.le_refl _⟩
    · rintro ⟨w, hw, p, hp⟩
      cases p with
      | nil => simpa [r15APKnow, r15APInc] using hw
      | forward e' q => simp [r15AffineWalkLength] at hp
      | backward e' q => simp [r15AffineWalkLength] at hp
  | succ k ih =>
    intro v e
    constructor
    · intro h
      simp only [r15APKnow, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with h | ⟨e', _, h⟩
      · obtain ⟨w, hw, p, hp⟩ := (ih v e).1 h
        exact ⟨w, hw, p, by omega⟩
      · rcases h with ⟨hs, h⟩ | ⟨hd, h⟩
        · obtain ⟨w, hw, p, hp⟩ := (ih (G.dst e') e).1 h
          subst hs
          exact ⟨w, hw, .forward e' p, by simp only [r15AffineWalkLength]; omega⟩
        · obtain ⟨w, hw, p, hp⟩ := (ih (G.src e') e).1 h
          subst hd
          exact ⟨w, hw, .backward e' p, by simp only [r15AffineWalkLength]; omega⟩
    · rintro ⟨w, hw, p, hp⟩
      simp only [r15APKnow, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      cases p with
      | nil => exact Or.inl ((ih _ e).2 ⟨_, hw, .nil _, Nat.zero_le _⟩)
      | forward e' q =>
        refine Or.inr ⟨e', List.mem_finRange e', Or.inl ⟨rfl, (ih _ e).2 ⟨_, hw, q, ?_⟩⟩⟩
        simp only [r15AffineWalkLength] at hp
        omega
      | backward e' q =>
        refine Or.inr ⟨e', List.mem_finRange e', Or.inr ⟨rfl, (ih _ e).2 ⟨_, hw, q, ?_⟩⟩⟩
        simp only [r15AffineWalkLength] at hp
        omega

/-- After `n-1` rounds a peer holds exactly the records of its component. -/
theorem r15APKnow_component {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) (e : Fin m) :
    r15APKnow G (n - 1) v e = true ↔ Nonempty (r15AffineWalk G v (G.src e)) := by
  rw [r15APKnow_iff]
  constructor
  · rintro ⟨w, hw, p, _⟩
    rcases hw with hw | hw
    · subst hw
      exact ⟨p⟩
    · subst hw
      exact ⟨r15AffineWalkAppend p (.backward e (.nil _))⟩
  · rintro hp
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1
      ((r15AffineForestRoot_reachable G v (G.src e)).2 hp)
    exact ⟨G.src e, Or.inl rfl, q, r15AffineForestRoot_length G v (G.src e) q hq⟩

/-- Peers joined by a walk hold the same records after `n-1` rounds. -/
theorem r15APKnow_agree {n m : Nat} (G : r15AffineGraph n m) {u v : Fin n}
    (p : r15AffineWalk G u v) (e : Fin m) :
    r15APKnow G (n - 1) u e = r15APKnow G (n - 1) v e := by
  apply Bool.eq_iff_iff.2
  rw [r15APKnow_component, r15APKnow_component]
  constructor
  · rintro ⟨q⟩
    exact ⟨r15AffineWalkAppend (r15AffineWalkReverse p) q⟩
  · rintro ⟨q⟩
    exact ⟨r15AffineWalkAppend p q⟩

/-- Consequently any fixed rule reading held records agrees within a component. -/
theorem r15APKnow_rule_agree {n m : Nat} (G : r15AffineGraph n m) {α : Type}
    (rule : (Fin m → Bool) → α) {u v : Fin n} (p : r15AffineWalk G u v) :
    rule (r15APKnow G (n - 1) u) = rule (r15APKnow G (n - 1) v) := by
  congr 1
  funext e
  exact r15APKnow_agree G p e

end Gat
end TreeCalculus

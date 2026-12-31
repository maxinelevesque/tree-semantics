/-
# Finite wire composition with visible closed loops

`Wire.Valid` describes fixed-point-free partial involutions. **`Wire.glue`**
joins and removes two sockets, reconnecting their partners and counting a
closed loop when the sockets already share a wire. **`Wire.compose`** performs
a finite list of joins, keeping every loop. `glue_valid` and `compose_valid`
prove involution preservation; `glue_support` proves exact support removal.
`compose_preserves` keeps wires outside the eliminated interface unchanged,
and `compose_loop_bound` bounds new loops by the number of joins.
`patch_valid` proves disjoint insertion of an injectively renamed wire store.
`patch_patch` commutes disjoint insertions; **`patch_compose`** moves insertion
past an outside finite composition, preserving the entire scalar count.

Not proved here. Elimination-order independence is proved in `IxWireOrder`
and `IxWirePerm`. Net invariant preservation is in `IxFiring`; the general
net diamond is established in `IxConfluence` using the common-store
comparison in `IxCommutation`.
No quotient discards any scalar loop.
-/

namespace TreeCalculus.Ix

/-- A wire store; an unwired port maps to `none`. -/
abbrev Wire (P : Type) := P → Option P

namespace Wire

/-- The wiring axioms, including the exclusion of a wire from a port to itself. -/
structure Valid {P : Type} (w : Wire P) : Prop where
  reverse : ∀ {p q}, w p = some q → w q = some p
  no_fixed : ∀ {p}, w p ≠ some p

theorem Valid.iff {P : Type} {w : Wire P} (h : Valid w) (p q : P) :
    w p = some q ↔ w q = some p := ⟨h.reverse, h.reverse⟩

/-- Remove the two joined ports and reconnect their partners. The second
component counts the closed loop created when those partners are each other.
On malformed input with an unwired joined port the store is left unchanged. -/
def glue {P : Type} [DecidableEq P] (w : Wire P) (x y : P) : Wire P × Nat :=
  if x = y then (w, 0) else
  match w x, w y with
  | some p, some q =>
    if p = y then
      ((fun z => if z = x ∨ z = y then none else w z), 1)
    else
      ((fun z => if z = x ∨ z = y then none
        else if z = p then some q else if z = q then some p else w z), 0)
  | _, _ => (w, 0)

/-- Bounded interface elimination. Exactly one recursive call is made for each
interface slot; traversing a chain is implemented by reconnecting its ends. -/
def compose {P : Type} [DecidableEq P] (w : Wire P) : List (P × P) → Wire P × Nat
  | [] => (w, 0)
  | (x, y) :: rest =>
    let first := glue w x y
    let later := compose first.1 rest
    (later.1, first.2 + later.2)

/-- A direct connection closed by gluing contributes one scalar loop. -/
theorem glue_loop {P : Type} [DecidableEq P] {w : Wire P} {x y : P}
    (hne : x ≠ y) (hxy : w x = some y) (hyx : w y = some x) :
    (glue w x y).2 = 1 := by
  simp [glue, hne, hxy, hyx]

/-- On a non-cyclic connection the partners become wired to each other. -/
theorem glue_reconnect {P : Type} [DecidableEq P] {w : Wire P} {x y p q : P}
    (hxy : x ≠ y) (hp : w x = some p) (hq : w y = some q)
    (hpy : p ≠ y) (hpx : p ≠ x) :
    (glue w x y).1 p = some q := by
  simp [glue, hxy, hp, hq, hpy, hpx]

private theorem remove_valid {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {x y : P} (hx : w x = some y) (hy : w y = some x) :
    Valid (fun z => if z = x ∨ z = y then none else w z) := by
  constructor
  · intro p q hpq
    by_cases hp : p = x ∨ p = y
    · simp [hp] at hpq
    have hpq' : w p = some q := by simpa [hp] using hpq
    have hqp := hw.reverse hpq'
    have hqx : q ≠ x := by
      intro e; subst q
      have he : p = y := Option.some.inj (hqp.symm.trans hx)
      exact hp (.inr he)
    have hqy : q ≠ y := by
      intro e; subst q
      have he : p = x := Option.some.inj (hqp.symm.trans hy)
      exact hp (.inl he)
    simpa [hqx, hqy] using hqp
  · intro p hp
    by_cases h : p = x ∨ p = y
    · simp [h] at hp
    · exact hw.no_fixed (by simpa [h] using hp)

private theorem reconnect_valid {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {x y p q : P} (hxy : x ≠ y)
    (hx : w x = some p) (hy : w y = some q) (hpy : p ≠ y) :
    Valid (fun z => if z = x ∨ z = y then none
      else if z = p then some q else if z = q then some p else w z) := by
  have hpx : p ≠ x := by intro e; subst p; exact hw.no_fixed hx
  have hqy : q ≠ y := by intro e; subst q; exact hw.no_fixed hy
  have hqx : q ≠ x := by
    intro e; subst q
    have he : y = p := Option.some.inj ((hw.reverse hy).symm.trans hx)
    exact hpy he.symm
  have hpq : p ≠ q := by
    intro e; subst q
    have he : x = y := Option.some.inj ((hw.reverse hx).symm.trans (hw.reverse hy))
    exact hxy he
  constructor
  · intro z t hzt
    by_cases hzx : z = x
    · simp [hzx] at hzt
    by_cases hzy : z = y
    · simp [hzy] at hzt
    by_cases hzp : z = p
    · subst z
      have ht : t = q := by simpa [hpx, hpy] using hzt.symm
      subst t
      simp [hqx, hqy, Ne.symm hpq]
    by_cases hzq : z = q
    · subst z
      have ht : t = p := by simpa [hqx, hqy, Ne.symm hpq] using hzt.symm
      subst t
      simp [hpx, hpy]
    have hzt' : w z = some t := by simpa [hzx, hzy, hzp, hzq] using hzt
    have htz := hw.reverse hzt'
    have htx : t ≠ x := by
      intro e; subst t
      exact hzp (Option.some.inj (htz.symm.trans hx))
    have hty : t ≠ y := by
      intro e; subst t
      exact hzq (Option.some.inj (htz.symm.trans hy))
    have htp : t ≠ p := by
      intro e; subst t
      exact hzx (Option.some.inj (htz.symm.trans (hw.reverse hx)))
    have htq : t ≠ q := by
      intro e; subst t
      exact hzy (Option.some.inj (htz.symm.trans (hw.reverse hy)))
    simpa [htx, hty, htp, htq] using htz
  · intro z hz
    by_cases hzx : z = x
    · simp [hzx] at hz
    by_cases hzy : z = y
    · simp [hzy] at hz
    by_cases hzp : z = p
    · subst z
      simp [hpx, hpy, Ne.symm hpq] at hz
    by_cases hzq : z = q
    · subst z
      simp [hqx, hqy, Ne.symm hpq, hpq] at hz
    exact hw.no_fixed (by simpa [hzx, hzy, hzp, hzq] using hz)

/-- **Joining two ports preserves partial-involution wiring.** This includes
the case where their wire closes to a port-free loop. -/
theorem glue_valid {P : Type} [DecidableEq P] {w : Wire P} (hw : Valid w) (x y : P) :
    Valid (glue w x y).1 := by
  by_cases he : x = y
  · simpa [glue, he] using hw
  cases hx : w x with
  | none => simpa [glue, he, hx] using hw
  | some p =>
    cases hy : w y with
    | none => simpa [glue, he, hx, hy] using hw
    | some q =>
      by_cases hp : p = y
      · subst p
        have hq : q = x := Option.some.inj (hy.symm.trans (hw.reverse hx))
        subst q
        simpa [glue, he, hx, hy] using remove_valid hw hx hy
      · simpa [glue, he, hx, hy, hp] using reconnect_valid hw he hx hy hp

/-- **Finite interface composition preserves partial-involution wiring.** -/
theorem compose_valid {P : Type} [DecidableEq P] {w : Wire P} (hw : Valid w)
    (joins : List (P × P)) : Valid (compose w joins).1 := by
  induction joins generalizing w with
  | nil => exact hw
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    exact ih (glue_valid hw x y)

theorem glue_loop_bound {P : Type} [DecidableEq P] (w : Wire P) (x y : P) :
    (glue w x y).2 ≤ 1 := by
  unfold glue
  split
  · exact Nat.zero_le _
  · split <;> (try split) <;> simp

/-- At most one loop is produced per eliminated interface slot. -/
theorem compose_loop_bound {P : Type} [DecidableEq P] (w : Wire P)
    (joins : List (P × P)) : (compose w joins).2 ≤ joins.length := by
  induction joins generalizing w with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    have hg := glue_loop_bound w x y
    have hr := ih (glue w x y).1
    simp only [compose, List.length_cons]
    omega

/-- Surgery preserves any wire whose two ends are not being eliminated. -/
theorem glue_preserves {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {x y p q : P} (hpq : w p = some q)
    (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) :
    (glue w x y).1 p = some q := by
  by_cases he : x = y
  · simpa [glue, he] using hpq
  cases hx : w x with
  | none => simpa [glue, he, hx] using hpq
  | some u =>
    cases hy : w y with
    | none => simpa [glue, he, hx, hy] using hpq
    | some v =>
      have hpu : p ≠ u := by
        intro e; subst u
        exact hqx (Option.some.inj (hpq.symm.trans (hw.reverse hx)))
      have hpv : p ≠ v := by
        intro e; subst v
        exact hqy (Option.some.inj (hpq.symm.trans (hw.reverse hy)))
      by_cases hu : u = y <;> simp [glue, he, hx, hy, hu, hpx, hpy, hpu, hpv, hpq]

/-- Exact support after joining two covered, distinct ports. No other port
is lost, including when the join closes a scalar loop. -/
theorem glue_support {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {x y : P} (hne : x ≠ y)
    (hx : (w x).isSome) (hy : (w y).isSome) (z : P) :
    ((glue w x y).1 z).isSome ↔ (w z).isSome ∧ z ≠ x ∧ z ≠ y := by
  cases ex : w x with
  | none => simp [ex] at hx
  | some p =>
    cases ey : w y with
    | none => simp [ey] at hy
    | some q =>
      have hpx : p ≠ x := by intro e; subst p; exact hw.no_fixed ex
      have hqy : q ≠ y := by intro e; subst q; exact hw.no_fixed ey
      have ep := hw.reverse ex
      have eq := hw.reverse ey
      by_cases hpy : p = y
      · simp [glue, hne, ex, ey, hpy, Option.isSome]
        by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy]
      · have hqx : q ≠ x := by
          intro e; subst q
          exact hpy (Option.some.inj (eq.symm.trans ex)).symm
        by_cases hzx : z = x
        · subst z; simp [glue, hne, ex, ey, hpy]
        by_cases hzy : z = y
        · subst z; simp [glue, hne, ex, ey, hpy]
        by_cases hzp : z = p
        · subst z; simp [glue, hne, ex, ey, hpy, hpx, ep, Option.isSome]
        by_cases hzq : z = q
        · subst z; simp [glue, hne, ex, ey, hpy, hqx, hqy, hzp, eq, Option.isSome]
        simp [glue, hne, ex, ey, hpy, hzx, hzy, hzp, hzq]

/-- A finite elimination leaves a wire untouched when neither endpoint occurs
in its list of sockets. This does not require a non-adjacency hypothesis on
any of the other wires. -/
theorem compose_preserves {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Valid w) {p q : P} (hpq : w p = some q)
    (joins : List (P × P))
    (hp : ∀ e ∈ joins, p ≠ e.1 ∧ p ≠ e.2)
    (hq : ∀ e ∈ joins, q ≠ e.1 ∧ q ≠ e.2) :
    (compose w joins).1 p = some q := by
  induction joins generalizing w with
  | nil => exact hpq
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    have hp' := hp (x, y) (by simp)
    have hq' := hq (x, y) (by simp)
    exact ih (glue_valid hw x y)
      (glue_preserves hw hpq hp'.1 hp'.2 hq'.1 hq'.2)
      (fun e he => hp e (by simp [he])) (fun e he => hq e (by simp [he]))

/-- Joining lists in succession is exactly concatenation, including the sum
of the scalar loop counts. This is a sequencing law, not order independence. -/
theorem compose_append {P : Type} [DecidableEq P] (w : Wire P)
    (xs ys : List (P × P)) :
    compose w (xs ++ ys) =
      let u := compose w xs
      let v := compose u.1 ys
      (v.1, u.2 + v.2) := by
  induction xs generalizing w with
  | nil => simp [compose]
  | cons e es ih =>
    rcases e with ⟨x, y⟩
    simp only [List.cons_append, compose, ih, Nat.add_assoc]

/-- Install a wire store on an injectively embedded, previously empty region.
The decoder identifies exactly that region, including its unwired ports. -/
def patch {P Q : Type} (old : Wire Q) (body : Wire P)
    (embed : P → Q) (decode : Q → Option P) : Wire Q := fun q =>
  match decode q with
  | some p => (body p).map embed
  | none => old q

/-- Disjoint insertion preserves involutive wiring. -/
theorem patch_valid {P Q : Type} {old : Wire Q} {body : Wire P}
    (ho : Valid old) (hb : Valid body) (embed : P → Q) (decode : Q → Option P)
    (hd : ∀ p, decode (embed p) = some p)
    (he : ∀ q p, decode q = some p → embed p = q)
    (empty : ∀ p, old (embed p) = none) : Valid (patch old body embed decode) := by
  have inj : ∀ p q, embed p = embed q → p = q := by
    intro p q hpq
    exact Option.some.inj ((hd p).symm.trans ((congrArg decode hpq).trans (hd q)))
  constructor
  · intro q t hqt
    cases eq : decode q with
    | some p =>
      cases ep : body p with
      | none => simp [patch, eq, ep] at hqt
      | some u =>
        have ht : embed u = t := Option.some.inj (by simpa [patch, eq, ep] using hqt)
        subst t
        rw [← he q p eq]
        simp [patch, hd, hb.reverse ep]
    | none =>
      have e : old q = some t := by simpa [patch, eq] using hqt
      have et := ho.reverse e
      have dt : decode t = none := by
        cases ht : decode t with
        | none => rfl
        | some p =>
          have ep := empty p
          rw [he t p ht, et] at ep
          cases ep
      simpa [patch, dt] using et
  · intro q hq
    cases eq : decode q with
    | none => exact ho.no_fixed (by simpa [patch, eq] using hq)
    | some p =>
      cases ep : body p with
      | none => simp [patch, eq, ep] at hq
      | some u =>
        have e : embed u = q := Option.some.inj (by simpa [patch, eq, ep] using hq)
        have up : u = p := inj u p (e.trans (he q p eq).symm)
        subst u
        exact hb.no_fixed ep

/-- Insertion on two disjoint decoded regions is independent of order. -/
theorem patch_patch {P Q R : Type} (old : Wire R) (a : Wire P) (b : Wire Q)
    (fa : P → R) (fb : Q → R) (da : R → Option P) (db : R → Option Q)
    (apart : ∀ z p q, da z = some p → db z = some q → False) :
    patch (patch old a fa da) b fb db = patch (patch old b fb db) a fa da := by
  funext z
  cases ha : da z with
  | none => cases hb : db z <;> simp [patch, ha, hb]
  | some p =>
    cases hb : db z with
    | none => simp [patch, ha, hb]
    | some q => exact False.elim (apart z p q ha hb)

/-- Insertion into an empty decoded region commutes with a join outside that
region, including its scalar count. This is an insertion-versus-elimination
law; it does not identify the two socket spaces of separate net firings. -/
theorem patch_glue {P Q : Type} [DecidableEq Q] {old : Wire Q} (hw : Valid old)
    (body : Wire P) (embed : P → Q) (decode : Q → Option P)
    (he : ∀ z p, decode z = some p → embed p = z)
    (empty : ∀ p, old (embed p) = none) {x y : Q}
    (dx : decode x = none) (dy : decode y = none) :
    glue (patch old body embed decode) x y =
      (patch (glue old x y).1 body embed decode, (glue old x y).2) := by
  by_cases hxy : x = y
  · simp [glue, hxy]
  cases hx : old x with
  | none => simp [glue, patch, hxy, dx, dy, hx]
  | some p =>
    cases hy : old y with
    | none => simp [glue, patch, hxy, dx, dy, hx, hy]
    | some q =>
      have partner : ∀ {z t}, old z = some t → decode t = none := by
        intro z t hzt
        cases ht : decode t with
        | none => rfl
        | some k =>
          have hk := empty k
          rw [he t k ht, hw.reverse hzt] at hk
          cases hk
      have dp := partner hx
      have dq := partner hy
      apply Prod.ext
      · funext z
        cases dz : decode z with
        | none => by_cases hpy : p = y <;>
            simp [glue, patch, hxy, dx, dy, dz, hx, hy, hpy]
        | some k =>
          have nzx : z ≠ x := by intro e; subst z; rw [dx] at dz; cases dz
          have nzy : z ≠ y := by intro e; subst z; rw [dy] at dz; cases dz
          have nzp : z ≠ p := by intro e; subst z; rw [dp] at dz; cases dz
          have nzq : z ≠ q := by intro e; subst z; rw [dq] at dz; cases dz
          by_cases hpy : p = y <;>
            simp [glue, patch, hxy, dx, dy, dz, hx, hy, hpy, nzx, nzy, nzp, nzq]
      · by_cases hpy : p = y <;> simp [glue, patch, hxy, dx, dy, hx, hy, hpy]

/-- Surgery cannot introduce a port that was unwired. -/
theorem glue_none {P : Type} [DecidableEq P] {w : Wire P} (hw : Valid w)
    {z : P} (hz : w z = none) (x y : P) : (glue w x y).1 z = none := by
  by_cases hxy : x = y
  · simpa [glue, hxy] using hz
  cases hx : w x with
  | none => simpa [glue, hxy, hx] using hz
  | some p =>
    cases hy : w y with
    | none => simpa [glue, hxy, hx, hy] using hz
    | some q =>
      have nzp : z ≠ p := by
        intro e; subst z; rw [hw.reverse hx] at hz; cases hz
      have nzq : z ≠ q := by
        intro e; subst z; rw [hw.reverse hy] at hz; cases hz
      by_cases hpy : p = y <;> by_cases hzx : z = x ∨ z = y <;>
        simp [glue, hxy, hx, hy, hpy, hzx, nzp, nzq, hz]

/-- Disjoint RHS insertion can be moved past an entire finite socket
composition. Both the remaining store and the scalar count are unchanged. -/
theorem patch_compose {P Q : Type} [DecidableEq Q] {old : Wire Q} (hw : Valid old)
    (body : Wire P) (embed : P → Q) (decode : Q → Option P)
    (he : ∀ z p, decode z = some p → embed p = z)
    (empty : ∀ p, old (embed p) = none) (js : List (Q × Q))
    (outside : ∀ e ∈ js, decode e.1 = none ∧ decode e.2 = none) :
    compose (patch old body embed decode) js =
      (patch (compose old js).1 body embed decode, (compose old js).2) := by
  induction js generalizing old with
  | nil => rfl
  | cons e js ih =>
    rcases e with ⟨x, y⟩
    have hj := outside (x, y) (by simp)
    have hg := patch_glue hw body embed decode he empty hj.1 hj.2
    have htail := ih (glue_valid hw x y)
      (fun p => glue_none hw (empty p) x y) (fun e he => outside e (by simp [he]))
    simp only [compose, hg]
    rw [htail]

end Wire
end TreeCalculus.Ix

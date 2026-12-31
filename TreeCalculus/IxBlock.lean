/-
# Block-partitioned updates and a two-dimensional Margolus step

Configurations are functions from cells to states. A partition is any function
from cells to block indices, including indices with empty fibers. The update
applies an arbitrary endomap to each fiber. **`update_injective_iff`**,
**`update_surjective_iff`**, and **`update_bijective_iff`** say that the global
property holds exactly when it holds on every block. No nonemptiness assumption
is needed, even for the converse directions; the empty-state case is handled
explicitly. **`update_leftInverse`** and **`update_rightInverse`** lift supplied
local inverses without choice. Choosing preimages for surjectivity, or choosing
an inverse from a bijectivity proof, uses classical choice.

On the integer plane, `tile` and `untile` identify configurations with families
of four-cell squares, with lower corners at twice the block index plus an
offset. `step` applies the same rule at offsets (0,0), then (1,1).
**`step_bijective_iff`** says that this two-phase step is bijective exactly when
the four-cell rule is. **`unstep_step`** and **`step_unstep`** reverse the phases
using the inverse rule; **`step_translate_even`** proves equivariance under all
even-vector translations. `phase_eq_update` identifies each phase with the
general `update` for the partition by `blockAt`. This is the classical block-partition construction
(Toffoli--Margolus, *Cellular Automata Machines*, 1987 [from memory, unchecked]),
developed independently of any interaction-net implementation.

Not proved here. There is no embedding of nets in the lattice, comparison of
synchronous rounds with asynchronous runs, liveness theorem, or quantum block
rule. These results do not establish any such property of disp's substrate.
-/

namespace TreeCalculus.Ix.Block

universe u v w

/-- Core Lean's injectivity and surjectivity, bundled as a proposition. -/
def Bijective {α : Type u} {γ : Type v} (f : α → γ) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-- States on precisely the cells assigned to block `b`. -/
abbrev Local {ι : Type u} {β : Type v} (blk : ι → β) (σ : Type w) (b : β) :=
  {i : ι // blk i = b} → σ

/-- Restriction of a global configuration to a fiber of the partition. -/
def restrict {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (c : ι → σ) (b : β) : Local blk σ b := fun i => c i.val

/-- Simultaneously apply each block's map, then select the output cell. -/
def update {ι : Type u} {β : Type v} {σ : Type w} (blk : ι → β)
    (F : (b : β) → Local blk σ b → Local blk σ b) (c : ι → σ) : ι → σ :=
  fun i => F (blk i) (restrict blk c (blk i)) ⟨i, rfl⟩

theorem restrict_update {ι : Type u} {β : Type v} {σ : Type w} (blk : ι → β)
    (F : (b : β) → Local blk σ b → Local blk σ b) (c : ι → σ) (b : β) :
    restrict blk (update blk F c) b = F b (restrict blk c b) := by
  funext ⟨i, hi⟩
  cases hi
  rfl

/-- Extend a local configuration using an explicitly supplied outside state. -/
noncomputable def extend {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (b : β) (x : Local blk σ b) (d : σ) : ι → σ := by
  classical
  exact fun i => if hi : blk i = b then x ⟨i, hi⟩ else d

theorem restrict_extend {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (b : β) (x : Local blk σ b) (d : σ) :
    restrict blk (extend blk b x d) b = x := by
  funext i
  simp [restrict, extend, i.property]

private theorem update_extend_eq {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (F : (b : β) → Local blk σ b → Local blk σ b)
    (b : β) (x y : Local blk σ b) (d : σ) (h : F b x = F b y) :
    update blk F (extend blk b x d) = update blk F (extend blk b y d) := by
  classical
  funext i
  by_cases hi : blk i = b
  · cases hi
    change F (blk i) (restrict blk (extend blk (blk i) x d) (blk i)) ⟨i, rfl⟩ =
      F (blk i) (restrict blk (extend blk (blk i) y d) (blk i)) ⟨i, rfl⟩
    rw [restrict_extend, restrict_extend, h]
  · have he : restrict blk (extend blk b x d) (blk i) =
        restrict blk (extend blk b y d) (blk i) := by
      funext j
      have hj : blk j.val ≠ b := fun hj => hi (j.property.symm.trans hj)
      simp [restrict, extend, hj]
    exact congrArg (fun z => F (blk i) z ⟨i, rfl⟩) he

/-- Injectivity is blockwise; neither direction requires inhabited states. -/
theorem update_injective_iff {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (F : (b : β) → Local blk σ b → Local blk σ b) :
    Function.Injective (update blk F) ↔ ∀ b, Function.Injective (F b) := by
  classical
  constructor
  · intro h b x y he
    by_cases hs : Nonempty σ
    · obtain ⟨d⟩ := hs
      have hg := h (update_extend_eq blk F b x y d he)
      have hr := congrArg (fun c => restrict blk c b) hg
      simpa only [restrict_extend] using hr
    · funext i
      exact False.elim (hs ⟨x i⟩)
  · intro h c d he
    funext i
    have hr := congrArg (fun z => restrict blk z (blk i)) he
    rw [restrict_update, restrict_update] at hr
    exact congrArg (fun z => z ⟨i, rfl⟩) (h (blk i) hr)

/-- Surjectivity is blockwise. Only assembling all preimages uses choice. -/
theorem update_surjective_iff {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (F : (b : β) → Local blk σ b → Local blk σ b) :
    Function.Surjective (update blk F) ↔ ∀ b, Function.Surjective (F b) := by
  classical
  constructor
  · intro h b y
    by_cases hs : Nonempty σ
    · obtain ⟨d⟩ := hs
      obtain ⟨c, hc⟩ := h (extend blk b y d)
      refine ⟨restrict blk c b, ?_⟩
      have hr := congrArg (fun z => restrict blk z b) hc
      simpa only [restrict_update, restrict_extend] using hr
    · refine ⟨y, ?_⟩
      funext i
      exact False.elim (hs ⟨y i⟩)
  · intro h c
    let x : (b : β) → Local blk σ b :=
      fun b => Classical.choose (h b (restrict blk c b))
    have hx (b : β) : F b (x b) = restrict blk c b :=
      Classical.choose_spec (h b (restrict blk c b))
    let d : ι → σ := fun i => x (blk i) ⟨i, rfl⟩
    have hd (b : β) : restrict blk d b = x b := by
      funext ⟨i, hi⟩
      cases hi
      rfl
    refine ⟨d, ?_⟩
    funext i
    change F (blk i) (restrict blk d (blk i)) ⟨i, rfl⟩ = c i
    rw [hd, hx]
    rfl

/-- A partitioned update is bijective exactly when all its local maps are. -/
theorem update_bijective_iff {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (F : (b : β) → Local blk σ b → Local blk σ b) :
    Bijective (update blk F) ↔ ∀ b, Bijective (F b) := by
  constructor
  · intro h b
    exact ⟨(update_injective_iff blk F).mp h.1 b,
      (update_surjective_iff blk F).mp h.2 b⟩
  · intro h
    exact ⟨(update_injective_iff blk F).mpr (fun b => (h b).1),
      (update_surjective_iff blk F).mpr (fun b => (h b).2)⟩

/-- A supplied blockwise left inverse lifts to a global left inverse. -/
theorem update_leftInverse {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (F G : (b : β) → Local blk σ b → Local blk σ b)
    (h : ∀ b, Function.LeftInverse (G b) (F b)) :
    Function.LeftInverse (update blk G) (update blk F) := by
  intro c
  funext i
  change G (blk i) (restrict blk (update blk F c) (blk i)) ⟨i, rfl⟩ = c i
  rw [restrict_update, h]
  rfl

/-- A supplied blockwise right inverse lifts to a global right inverse. -/
theorem update_rightInverse {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (F G : (b : β) → Local blk σ b → Local blk σ b)
    (h : ∀ b, Function.RightInverse (G b) (F b)) :
    Function.RightInverse (update blk G) (update blk F) :=
  update_leftInverse blk G F h

/-- Choice of inverse for a bijective endomap; unnecessary with supplied inverses. -/
noncomputable def inverse {α : Type u} (f : α → α) (h : Bijective f) : α → α :=
  fun y => Classical.choose (h.2 y)

theorem inverse_right {α : Type u} (f : α → α) (h : Bijective f) (y : α) :
    f (inverse f h y) = y := Classical.choose_spec (h.2 y)

theorem inverse_left {α : Type u} (f : α → α) (h : Bijective f) (x : α) :
    inverse f h (f x) = x := h.1 (inverse_right f h (f x))

/-- In particular the chosen local inverses invert the partitioned update. -/
theorem update_inverse {ι : Type u} {β : Type v} {σ : Type w}
    (blk : ι → β) (F : (b : β) → Local blk σ b → Local blk σ b)
    (h : ∀ b, Bijective (F b)) :
    Function.LeftInverse (update blk (fun b => inverse (F b) (h b))) (update blk F) ∧
    Function.RightInverse (update blk (fun b => inverse (F b) (h b))) (update blk F) :=
  ⟨update_leftInverse blk F _ (fun b => inverse_left (F b) (h b)),
    update_rightInverse blk F _ (fun b => inverse_right (F b) (h b))⟩

/-- The integer plane, used both for cells and for block indices. -/
abbrev Site := Int × Int

/-- Either 0 or 1, represented as a bounded integer to avoid coordinate casts. -/
abbrev Bit := {n : Int // 0 ≤ n ∧ n < 2}

/-- The four positions inside a 2×2 square, with fixed coordinate orientation. -/
abbrev Corner := Bit × Bit

/-- A four-cell local state; no finiteness assumption on the cell-state type. -/
abbrev Quad (σ : Type u) := Corner → σ

/-- Physical position of corner `q` in block `b` of the offset partition. -/
def site (off b : Site) (q : Corner) : Site :=
  (2 * b.1 + q.1.val + off.1, 2 * b.2 + q.2.val + off.2)

/-- Euclidean integer division assigns every cell, including negative cells. -/
def blockAt (off p : Site) : Site := ((p.1 - off.1) / 2, (p.2 - off.2) / 2)

/-- The two Euclidean remainders select one of the square's four corners. -/
def cornerAt (off p : Site) : Corner :=
  (⟨(p.1 - off.1) % 2, by omega⟩, ⟨(p.2 - off.2) % 2, by omega⟩)

theorem blockAt_site (off b : Site) (q : Corner) : blockAt off (site off b q) = b := by
  have h₁ := q.1.property
  have h₂ := q.2.property
  apply Prod.ext <;> simp only [blockAt, site] <;> omega

theorem cornerAt_site (off b : Site) (q : Corner) : cornerAt off (site off b q) = q := by
  have h₁ := q.1.property
  have h₂ := q.2.property
  apply Prod.ext <;> apply Subtype.ext <;> simp only [cornerAt, site] <;> omega

theorem site_blockAt_cornerAt (off p : Site) :
    site off (blockAt off p) (cornerAt off p) = p := by
  apply Prod.ext <;> simp only [site, blockAt, cornerAt] <;> omega

/-- Read all four cells of every block. -/
def tile {σ : Type u} (off : Site) (c : Site → σ) : Site → Quad σ :=
  fun b q => c (site off b q)

/-- Assemble a lattice configuration from the disjoint squares. -/
def untile {σ : Type u} (off : Site) (t : Site → Quad σ) : Site → σ :=
  fun p => t (blockAt off p) (cornerAt off p)

theorem tile_untile {σ : Type u} (off : Site) (t : Site → Quad σ) :
    tile off (untile off t) = t := by
  funext b q
  simp only [tile, untile, blockAt_site, cornerAt_site]

theorem untile_tile {σ : Type u} (off : Site) (c : Site → σ) :
    untile off (tile off c) = c := by
  funext p
  exact congrArg c (site_blockAt_cornerAt off p)

/-- One homogeneous partitioned phase at the given offset. -/
def phase {σ : Type u} (off : Site) (f : Quad σ → Quad σ) (c : Site → σ) : Site → σ :=
  untile off (fun b => f (tile off c b))

theorem tile_phase {σ : Type u} (off : Site) (f : Quad σ → Quad σ) (c : Site → σ) :
    tile off (phase off f c) = fun b => f (tile off c b) := tile_untile off _

/-- A lattice phase is the general partitioned `update` for the partition by
`blockAt off`, with the four-cell rule read through `site` and `cornerAt`. Results
about arbitrary block families therefore apply to each phase. -/
theorem phase_eq_update {σ : Type u} (off : Site) (f : Quad σ → Quad σ) :
    phase off f =
      update (blockAt off) (fun b x i =>
        f (fun q => x ⟨site off b q, blockAt_site off b q⟩) (cornerAt off i.val)) := by
  funext c p
  rfl

/-- A phase is injective exactly when its common four-cell map is. -/
theorem phase_injective_iff {σ : Type u} (off : Site) (f : Quad σ → Quad σ) :
    Function.Injective (phase off f) ↔ Function.Injective f := by
  constructor
  · intro h x y he
    have hp : phase off f (untile off (fun _ => x)) =
        phase off f (untile off (fun _ => y)) := by
      simp only [phase, tile_untile, he]
    have ht := congrArg (fun c => tile off c (0, 0)) (h hp)
    simpa only [tile_untile] using ht
  · intro h c d he
    have ht := congrArg (tile off) he
    rw [tile_phase, tile_phase] at ht
    have hc : tile off c = tile off d := funext (fun b => h (congrFun ht b))
    have hu := congrArg (untile off) hc
    simpa only [untile_tile] using hu

/-- A phase is surjective exactly when its common four-cell map is. -/
theorem phase_surjective_iff {σ : Type u} (off : Site) (f : Quad σ → Quad σ) :
    Function.Surjective (phase off f) ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨c, hc⟩ := h (untile off (fun _ => y))
    refine ⟨tile off c (0, 0), ?_⟩
    have ht := congrArg (tile off) hc
    rw [tile_phase, tile_untile] at ht
    exact congrFun ht (0, 0)
  · intro h c
    let t : Site → Quad σ := fun b => Classical.choose (h (tile off c b))
    have ht : (fun b => f (t b)) = tile off c :=
      funext (fun b => Classical.choose_spec (h (tile off c b)))
    refine ⟨untile off t, ?_⟩
    simp only [phase, tile_untile, ht, untile_tile]

/-- A homogeneous square partition is bijective exactly when its rule is. -/
theorem phase_bijective_iff {σ : Type u} (off : Site) (f : Quad σ → Quad σ) :
    Bijective (phase off f) ↔ Bijective f := by
  exact ⟨fun h => ⟨(phase_injective_iff off f).mp h.1,
      (phase_surjective_iff off f).mp h.2⟩,
    fun h => ⟨(phase_injective_iff off f).mpr h.1,
      (phase_surjective_iff off f).mpr h.2⟩⟩

theorem phase_leftInverse {σ : Type u} (off : Site) (f g : Quad σ → Quad σ)
    (h : Function.LeftInverse g f) : Function.LeftInverse (phase off g) (phase off f) := by
  intro c
  have hg : (fun b => g (f (tile off c b))) = tile off c := funext fun b => h (tile off c b)
  simp only [phase, tile_untile]
  rw [hg, untile_tile]

/-- The even partition followed by the odd partition, with one common rule. -/
def step {σ : Type u} (f : Quad σ → Quad σ) (c : Site → σ) : Site → σ :=
  phase (1, 1) f (phase (0, 0) f c)

/-- The reverse schedule: odd partition first, then even partition. -/
def unstep {σ : Type u} (g : Quad σ → Quad σ) (c : Site → σ) : Site → σ :=
  phase (0, 0) g (phase (1, 1) g c)

/-- Bijectivity of the full two-phase Margolus step reflects the local rule. -/
theorem step_bijective_iff {σ : Type u} (f : Quad σ → Quad σ) :
    Bijective (step f) ↔ Bijective f := by
  constructor
  · intro h
    have hi : Function.Injective (phase (0, 0) f) := by
      intro c d he
      exact h.1 (congrArg (phase (1, 1) f) he)
    have hs : Function.Surjective (phase (1, 1) f) := by
      intro c
      obtain ⟨d, hd⟩ := h.2 c
      exact ⟨phase (0, 0) f d, hd⟩
    exact ⟨(phase_injective_iff (0, 0) f).mp hi,
      (phase_surjective_iff (1, 1) f).mp hs⟩
  · intro h
    have he := (phase_bijective_iff (0, 0) f).mpr h
    have ho := (phase_bijective_iff (1, 1) f).mpr h
    exact ⟨ho.1.comp he.1, ho.2.comp he.2⟩

/-- Reverse the phases and use a supplied left inverse of the four-cell rule. -/
theorem unstep_step {σ : Type u} (f g : Quad σ → Quad σ)
    (h : Function.LeftInverse g f) (c : Site → σ) : unstep g (step f c) = c := by
  change phase (0, 0) g (phase (1, 1) g (phase (1, 1) f (phase (0, 0) f c))) = c
  rw [phase_leftInverse (1, 1) f g h, phase_leftInverse (0, 0) f g h]

/-- The other inverse law uses the same reversed schedule. -/
theorem step_unstep {σ : Type u} (f g : Quad σ → Quad σ)
    (h : Function.RightInverse g f) (c : Site → σ) : step f (unstep g c) = c := by
  change phase (1, 1) f (phase (0, 0) f (phase (0, 0) g (phase (1, 1) g c))) = c
  rw [phase_leftInverse (0, 0) g f h, phase_leftInverse (1, 1) g f h]

/-- For a bijective rule, `unstep` of its chosen inverse is a two-sided inverse. -/
theorem step_inverse {σ : Type u} (f : Quad σ → Quad σ) (h : Bijective f) :
    Function.LeftInverse (unstep (inverse f h)) (step f) ∧
    Function.RightInverse (unstep (inverse f h)) (step f) :=
  ⟨unstep_step f _ (inverse_left f h), step_unstep f _ (inverse_right f h)⟩

/-- Add a vector to a cell or block coordinate. -/
def shift (v p : Site) : Site := (p.1 + v.1, p.2 + v.2)

/-- All even vectors have this form. -/
def double (v : Site) : Site := (2 * v.1, 2 * v.2)

/-- Pullback convention: the translated configuration at `p` reads `p + v`. -/
def translate {σ : Type u} (v : Site) (c : Site → σ) : Site → σ := fun p => c (shift v p)

theorem blockAt_shift_even (off v p : Site) :
    blockAt off (shift (double v) p) = shift v (blockAt off p) := by
  apply Prod.ext <;> simp only [blockAt, shift, double] <;> omega

theorem cornerAt_shift_even (off v p : Site) :
    cornerAt off (shift (double v) p) = cornerAt off p := by
  apply Prod.ext <;> apply Subtype.ext <;> simp only [cornerAt, shift, double] <;> omega

theorem tile_translate_even {σ : Type u} (off v : Site) (c : Site → σ) (b : Site) :
    tile off (translate (double v) c) b = tile off c (shift v b) := by
  funext q
  apply congrArg c
  apply Prod.ext <;> simp only [shift, double, site] <;> omega

/-- Every phase commutes with translations preserving its square partition. -/
theorem phase_translate_even {σ : Type u} (off v : Site) (f : Quad σ → Quad σ)
    (c : Site → σ) :
    phase off f (translate (double v) c) = translate (double v) (phase off f c) := by
  funext p
  change f (tile off (translate (double v) c) (blockAt off p)) (cornerAt off p) =
    f (tile off c (blockAt off (shift (double v) p))) (cornerAt off (shift (double v) p))
  rw [tile_translate_even, blockAt_shift_even, cornerAt_shift_even]

/-- The complete Margolus step commutes with all even-vector translations. -/
theorem step_translate_even {σ : Type u} (v : Site) (f : Quad σ → Quad σ)
    (c : Site → σ) : step f (translate (double v) c) = translate (double v) (step f c) := by
  unfold step
  rw [phase_translate_even, phase_translate_even]

end TreeCalculus.Ix.Block
